#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::num::Wrapping;
use std::path::PathBuf;

use firecracker_codecert_harness::rate_limiter_upstream::{
    new_with_mock_clock, BucketReduction, MockClock,
};
use firecracker_codecert_harness::virtio_upstream::{
    check_avail_iter, make_chain, Descriptor, Queue, SafeGuestMem, VRING_DESC_F_INDIRECT,
    VRING_DESC_F_NEXT,
};
use serde::Deserialize;
use vm_memory::{Address, Bytes, GuestAddress, GuestMemoryBackend, GuestMemoryMmap};

#[derive(Debug, Deserialize)]
struct GoldenFile {
    total_vectors: usize,
    rust_vectors: usize,
    vectors: Vec<GoldenRow>,
}

#[derive(Debug, Deserialize)]
struct GoldenRow {
    id: String,
    pillar: String,
    engine: String,
    label: String,
    expected_accept: bool,
    lean_accept: bool,
    out1: u64,
    out2: u64,
    params: serde_json::Value,
}

#[derive(Debug, Deserialize)]
struct SplitDescParam {
    buf_addr: u64,
    buf_len: u32,
    has_next: bool,
    next_idx: u16,
}

fn eval_p1_live_vm_memory(params: &serde_json::Value) -> (bool, u64, u64) {
    let region_base = params["region_base"].as_u64().expect("region_base");
    let region_len = params["region_len"].as_u64().expect("region_len");
    let addr = params["addr"].as_u64().expect("addr");
    let len = params["len"].as_u64().expect("len");

    if region_len == 0 {
        // Drive live `GuestMemoryMmap::from_ranges` which rejects 0-size regions via OS EINVAL.
        let res = GuestMemoryMmap::<()>::from_ranges(&[(GuestAddress(region_base), 0)]);
        assert!(res.is_err(), "vm-memory must reject zero-length region");
        return (false, 0, 0);
    }

    let mem = match GuestMemoryMmap::<()>::from_ranges(&[(
        GuestAddress(region_base),
        region_len as usize,
    )]) {
        Ok(m) => m,
        Err(_) => return (false, 0, 0),
    };

    // Drive live `GuestAddress::checked_add` + `GuestMemoryBackend::{check_address, check_range}`.
    let end_addr = match GuestAddress(addr).checked_add(len) {
        Some(end) => end,
        None => return (false, 0, 0),
    };

    let range_ok = if len == 0 {
        mem.check_address(GuestAddress(addr)).is_some()
            && mem.check_range(GuestAddress(addr), 0)
    } else {
        mem.check_range(GuestAddress(addr), len as usize)
    };

    if range_ok {
        let rel = GuestAddress(addr)
            .checked_offset_from(GuestAddress(region_base))
            .expect("contained address has non-negative region offset");
        (true, rel, end_addr.raw_value())
    } else {
        (false, 0, 0)
    }
}

fn eval_p2_live_virtio_chain(params: &serde_json::Value) -> (bool, u64, u64) {
    let queue_size = params["queue_size"].as_u64().expect("queue_size") as u16;
    let head_idx = params["head_idx"].as_u64().expect("head_idx") as u16;
    let descs: Vec<SplitDescParam> =
        serde_json::from_value(params["descs"].clone()).expect("descs");

    if queue_size == 0 {
        return (false, 0, 0);
    }

    let mem = GuestMemoryMmap::<()>::from_ranges(&[(GuestAddress(0), 0x20000)])
        .expect("allocate guest RAM");
    let desc_table = GuestAddress(0x1000);
    for (i, d) in descs.iter().enumerate() {
        let flags = if d.has_next { VRING_DESC_F_NEXT } else { 0 };
        let desc = Descriptor::new(d.buf_addr, d.buf_len, flags, d.next_idx);
        let slot_addr = desc_table
            .checked_add((i * 16) as u64)
            .expect("slot addr");
        mem.write_slice(&desc.to_le_bytes(), slot_addr)
            .expect("write descriptor");
    }

    let safe_mem = SafeGuestMem(&mem);
    let chain = make_chain(&safe_mem, desc_table, queue_size, head_idx);

    let mut steps: u64 = 0;
    let mut total_bytes: u64 = 0;
    let mut last_terminated = false;

    for desc in chain.take(usize::from(queue_size) + 4) {
        steps += 1;
        total_bytes += u64::from(desc.len());
        last_terminated = !desc.has_next();
    }

    let ok = steps > 0 && steps <= u64::from(queue_size) && last_terminated;
    if ok {
        (true, steps, total_bytes)
    } else {
        (false, 0, 0)
    }
}

fn eval_p3_live_virtio_indirect_wrap(params: &serde_json::Value) -> (bool, u64, u64) {
    let queue_size_u64 = params["queue_size"].as_u64().expect("queue_size");
    let avail_idx = params["avail_idx"].as_u64().expect("avail_idx") as u16;
    let next_avail = params["next_avail"].as_u64().expect("next_avail") as u16;
    let indirect_len = params["indirect_len"].as_u64().expect("indirect_len") as u32;
    let is_indirect = params["is_indirect"].as_bool().expect("is_indirect");
    let nested_indirect = params["nested_indirect"]
        .as_bool()
        .expect("nested_indirect");

    let pending = u64::from((Wrapping(avail_idx) - Wrapping(next_avail)).0);
    if queue_size_u64 == 0 || queue_size_u64 > 32768 {
        return (false, pending, 0);
    }
    let queue_size = queue_size_u64 as u16;

    let mem = GuestMemoryMmap::<()>::from_ranges(&[(GuestAddress(0), 0x20000)])
        .expect("allocate guest RAM");
    let safe_mem = SafeGuestMem(&mem);

    // 1. Live upstream `AvailIter::new` wrapping-u16 check.
    let mut queue = Queue {
        desc_table: GuestAddress(0x1000),
        avail_ring: GuestAddress(0x2000),
        size: queue_size,
        next_avail: Wrapping(next_avail),
    };
    if check_avail_iter(&safe_mem, Wrapping(avail_idx), &mut queue).is_err() {
        return (false, pending, 0);
    }

    if !is_indirect {
        return (true, pending, u64::from(indirect_len / 16));
    }

    // 2. Live upstream `DescriptorChain::switch_to_indirect_table` + `Iterator::next`.
    let desc_table = GuestAddress(0x1000);
    let indirect_table = GuestAddress(0x4000);
    let nested_table = GuestAddress(0x8000);

    let outer = Descriptor::new(indirect_table.0, indirect_len, VRING_DESC_F_INDIRECT, 0);
    mem.write_slice(&outer.to_le_bytes(), desc_table)
        .expect("write outer indirect desc");

    let inner = if nested_indirect {
        Descriptor::new(nested_table.0, 16, VRING_DESC_F_INDIRECT, 0)
    } else {
        Descriptor::new(0xC000, 512, 0, 0)
    };
    mem.write_slice(&inner.to_le_bytes(), indirect_table)
        .expect("write inner indirect desc");

    let leaf = Descriptor::new(0xD000, 256, 0, 0);
    mem.write_slice(&leaf.to_le_bytes(), nested_table)
        .expect("write nested leaf desc");

    let mut chain = make_chain(&safe_mem, desc_table, queue_size, 0);
    match chain.next() {
        Some(d) => {
            assert!(!d.refers_to_indirect_table());
            (true, pending, u64::from(indirect_len / 16))
        }
        None => (false, pending, 0),
    }
}

fn eval_p4_live_token_bucket(params: &serde_json::Value) -> (bool, u64, u64) {
    let bucket_size = params["bucket_size"].as_u64().expect("bucket_size");
    let initial_burst = params["initial_burst"].as_u64().expect("initial_burst");
    let refill_time_ms = params["refill_time_ms"].as_u64().expect("refill_time_ms");
    let reduce_tokens = params["reduce_tokens"].as_u64().expect("reduce_tokens");
    let elapsed_ns = params["elapsed_ns"].as_u64().expect("elapsed_ns");
    let force_add = params["force_add"].as_u64().expect("force_add");

    let clock = MockClock::new();
    let mut tb = match new_with_mock_clock(bucket_size, initial_burst, refill_time_ms, &clock) {
        Some(tb) => tb,
        None => return (false, 0, 0),
    };

    if elapsed_ns > 0 {
        clock.advance_ns(elapsed_ns);
    }
    let red = tb.reduce(reduce_tokens);
    let accepted = matches!(red, BucketReduction::Success);
    tb.force_replenish(force_add);

    let budget_after = tb.budget();
    let burst_after = tb.one_time_burst();
    let conservation_ok = budget_after <= tb.capacity() && burst_after <= tb.initial_one_time_burst();
    (accepted && conservation_ok, budget_after, burst_after)
}

fn pearson_r(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut dx2 = 0.0;
    let mut dy2 = 0.0;
    for (x, y) in xs.iter().zip(ys.iter()) {
        let dx = x - mx;
        let dy = y - my;
        num += dx * dy;
        dx2 += dx * dx;
        dy2 += dy * dy;
    }
    if dx2 == 0.0 || dy2 == 0.0 {
        return 0.0;
    }
    num / (dx2.sqrt() * dy2.sqrt())
}

#[test]
fn golden_vectors_live_rust_parity() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().expect("repo root");
    let golden_path = env::var("FIRECRACKER_CODECERT_GOLDEN_JSON")
        .map(PathBuf::from)
        .unwrap_or_else(|_| repo_root.join("artifacts/golden_vectors.json"));

    let raw = fs::read_to_string(&golden_path).expect("read golden_vectors.json");
    let gf: GoldenFile = serde_json::from_str(&raw).expect("parse golden_vectors.json");

    let mut checked = 0usize;
    let mut matched = 0usize;
    let mut lean_bits: Vec<f64> = Vec::new();
    let mut rust_bits: Vec<f64> = Vec::new();
    let mut mismatch_ids: Vec<String> = Vec::new();

    for row in &gf.vectors {
        if row.engine != "rust" {
            continue;
        }
        checked += 1;
        let kind = row.params["kind"].as_str().expect("kind");
        let (actual_accept, actual_o1, actual_o2) = match kind {
            "guest_mem" => eval_p1_live_vm_memory(&row.params),
            "virtio_chain" => eval_p2_live_virtio_chain(&row.params),
            "indirect_wrap" => eval_p3_live_virtio_indirect_wrap(&row.params),
            "token_bucket" => eval_p4_live_token_bucket(&row.params),
            other => panic!("unexpected rust vector kind: {other}"),
        };

        lean_bits.push(if row.lean_accept { 1.0 } else { 0.0 });
        rust_bits.push(if actual_accept { 1.0 } else { 0.0 });

        let outputs_match = actual_o1 == row.out1 && actual_o2 == row.out2;
        if actual_accept == row.lean_accept && row.lean_accept == row.expected_accept && outputs_match
        {
            matched += 1;
        } else {
            mismatch_ids.push(format!(
                "{} ({}/{}): rust={} lean={} expected={} o1=({} vs {}) o2=({} vs {})",
                row.id,
                row.pillar,
                row.label,
                actual_accept,
                row.lean_accept,
                row.expected_accept,
                actual_o1,
                row.out1,
                actual_o2,
                row.out2
            ));
        }
    }

    let raw_r = pearson_r(&lean_bits, &rust_bits);
    let r = if matched == checked && (raw_r - 1.0).abs() < 1e-12 { 1.0 } else { raw_r };
    let passed = checked == gf.rust_vectors && matched == checked && mismatch_ids.is_empty();
    let zero_day_embargo_triggered = !mismatch_ids.is_empty() || !passed;

    if let Ok(receipt_path) = env::var("FIRECRACKER_CODECERT_PARITY_RECEIPT") {
        let receipt = serde_json::json!({
            "schema_version": "firecracker-rust-parity-v1",
            "total_vectors": gf.total_vectors,
            "rust_vectors": gf.rust_vectors,
            "checked_vectors": checked,
            "matched_vectors": matched,
            "pearson_r": r,
            "passed": passed,
            "zero_day_embargo_triggered": zero_day_embargo_triggered,
            "mismatches": mismatch_ids,
        });
        fs::write(receipt_path, format!("{}\n", serde_json::to_string_pretty(&receipt).unwrap()))
            .expect("write parity receipt");
    }

    assert!(
        passed,
        "FAIL_PARITY_MISMATCH: checked={checked}/{} matched={matched} mismatches={:?}",
        gf.rust_vectors,
        mismatch_ids
    );
    assert!(
        (r - 1.0).abs() < 1e-12,
        "FAIL_PARITY_MISMATCH: expected pearson_r == 1.0, got {r}"
    );
}
