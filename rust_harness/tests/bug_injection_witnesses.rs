#![forbid(unsafe_code)]

use std::panic::{catch_unwind, AssertUnwindSafe};

use firecracker_codecert_harness::rate_limiter_upstream::{new_with_mock_clock, MockClock};
use firecracker_codecert_harness::virtio_upstream::{
    make_chain, Descriptor, SafeGuestMem, VRING_DESC_F_INDIRECT, VRING_DESC_F_NEXT,
};
use vm_memory::{Address, Bytes, GuestAddress, GuestMemoryBackend, GuestMemoryMmap};

fn run_with_witness_token<F: FnOnce()>(token: &str, f: F) {
    if let Err(payload) = catch_unwind(AssertUnwindSafe(f)) {
        let msg = if let Some(s) = payload.downcast_ref::<&str>() {
            (*s).to_string()
        } else if let Some(s) = payload.downcast_ref::<String>() {
            s.clone()
        } else {
            "unknown panic".to_string()
        };
        if msg.contains(token) {
            panic!("{msg}");
        } else {
            panic!("{token}: {msg}");
        }
    }
}

#[test]
fn m1_vmmem_wrapping_gpa_add() {
    run_with_witness_token("WITNESS_M1_VMMEM_WRAPPING_GPA_ADD", || {
        let mem = GuestMemoryMmap::<()>::from_ranges(&[(GuestAddress(0), 0x10000)])
            .expect("allocate guest RAM");
        let wrap_gpa = GuestAddress(u64::MAX - 15);

        let added = wrap_gpa.checked_add(32);
        assert!(
            added.is_none(),
            "WITNESS_M1_VMMEM_WRAPPING_GPA_ADD: GuestAddress::checked_add wrapped to {:?}",
            added
        );

        let checked_off = mem.checked_offset(wrap_gpa, 32);
        assert!(
            checked_off.is_none(),
            "WITNESS_M1_VMMEM_WRAPPING_GPA_ADD: GuestMemoryBackend::checked_offset wrapped into mapped RAM at {:?}",
            checked_off
        );
    });
}

#[test]
fn m2_virtio_drop_chain_ttl_cycle() {
    run_with_witness_token("WITNESS_M2_VIRTIO_DROP_CHAIN_TTL_CYCLE", || {
        const QUEUE_SIZE: u16 = 4;
        let mem = GuestMemoryMmap::<()>::from_ranges(&[(GuestAddress(0), 0x10000)])
            .expect("allocate guest RAM");
        let desc_table = GuestAddress(0x1000);

        // 2-cycle: desc[0] -> desc[1] -> desc[0]
        let d0 = Descriptor::new(0x4000, 64, VRING_DESC_F_NEXT, 1);
        let d1 = Descriptor::new(0x5000, 64, VRING_DESC_F_NEXT, 0);
        mem.write_slice(&d0.to_le_bytes(), desc_table).unwrap();
        mem.write_slice(&d1.to_le_bytes(), desc_table.checked_add(16).unwrap())
            .unwrap();

        let safe_mem = SafeGuestMem(&mem);
        let chain = make_chain(&safe_mem, desc_table, QUEUE_SIZE, 0);
        let yielded = chain.take(usize::from(QUEUE_SIZE) + 4).count();
        assert!(
            yielded <= usize::from(QUEUE_SIZE),
            "WITNESS_M2_VIRTIO_DROP_CHAIN_TTL_CYCLE: circular chain exceeded queue_size ({yielded} > {QUEUE_SIZE})"
        );
    });
}

#[test]
fn m3_virtio_allow_nested_indirect() {
    run_with_witness_token("WITNESS_M3_VIRTIO_ALLOW_NESTED_INDIRECT", || {
        let mem = GuestMemoryMmap::<()>::from_ranges(&[(GuestAddress(0), 0x20000)])
            .expect("allocate guest RAM");
        let desc_table = GuestAddress(0x1000);
        let indirect_a = GuestAddress(0x4000);
        let indirect_b = GuestAddress(0x8000);

        let outer = Descriptor::new(indirect_a.0, 32, VRING_DESC_F_INDIRECT, 0);
        let nested = Descriptor::new(indirect_b.0, 16, VRING_DESC_F_INDIRECT, 0);
        let leaf = Descriptor::new(0xC000, 256, 0, 0);

        mem.write_slice(&outer.to_le_bytes(), desc_table).unwrap();
        mem.write_slice(&nested.to_le_bytes(), indirect_a).unwrap();
        mem.write_slice(&leaf.to_le_bytes(), indirect_b).unwrap();

        let safe_mem = SafeGuestMem(&mem);
        let mut chain = make_chain(&safe_mem, desc_table, 16, 0);
        let got = chain.next();
        assert!(
            got.is_none(),
            "WITNESS_M3_VIRTIO_ALLOW_NESTED_INDIRECT: nested VRING_DESC_F_INDIRECT yielded {:?}",
            got
        );
    });
}

#[test]
fn m4_token_bucket_overflow() {
    run_with_witness_token("WITNESS_M4_TOKEN_BUCKET_OVERFLOW", || {
        let clock = MockClock::new();
        let mut tb = new_with_mock_clock(1000, 0, 1000, &clock).expect("valid token bucket");
        let _ = tb.reduce(200);
        assert_eq!(tb.budget(), 800);

        // Over-replenishing by 900 MUST clamp strictly at capacity 1000.
        tb.force_replenish(900);
        assert!(
            tb.budget() <= tb.capacity(),
            "WITNESS_M4_TOKEN_BUCKET_OVERFLOW: budget {} exceeded capacity {}",
            tb.budget(),
            tb.capacity()
        );
        assert_eq!(
            tb.budget(),
            1000,
            "WITNESS_M4_TOKEN_BUCKET_OVERFLOW: expected clamped budget 1000, got {}",
            tb.budget()
        );
    });
}
