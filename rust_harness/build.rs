#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::PathBuf;

fn extract_unique_slice(src: &str, start_anchor: &str, end_anchor: &str, label: &str) -> String {
    let starts: Vec<usize> = src.match_indices(start_anchor).map(|(i, _)| i).collect();
    assert_eq!(
        starts.len(),
        1,
        "{label}: expected unique start anchor `{start_anchor}`, found {}",
        starts.len()
    );
    let s = starts[0];
    let tail = &src[s..];
    let ends: Vec<usize> = tail.match_indices(end_anchor).map(|(i, _)| i).collect();
    assert_eq!(
        ends.len(),
        1,
        "{label}: expected unique end anchor `{end_anchor}`, found {}",
        ends.len()
    );
    tail[..ends[0]].to_string()
}

fn main() {
    println!("cargo::rustc-check-cfg=cfg(kani)");
    println!("cargo:rerun-if-env-changed=FIRECRACKER_CODECERT_REBUILD_NONCE");

    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().expect("repo root").to_path_buf();
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));

    // 1. Verbatim upstream `virtio-queue/src/chain.rs` (DescriptorChain struct + switch_to_indirect_table + Iterator::next)
    let chain_path = repo_root.join("third_party/vm-virtio/virtio-queue/src/chain.rs");
    println!("cargo:rerun-if-changed={}", chain_path.display());
    let chain_raw = fs::read_to_string(&chain_path)
        .expect("read third_party/vm-virtio/virtio-queue/src/chain.rs")
        .replace("\r\n", "\n");

    let chain_head = extract_unique_slice(
        &chain_raw,
        "/// A virtio descriptor chain.",
        "/// Return an iterator that only yields the readable descriptors in the chain.",
        "virtio-queue/chain.rs head",
    );
    let chain_tail = extract_unique_slice(
        &chain_raw,
        "// Alters the internal state of the `DescriptorChain` to switch iterating over an",
        "/// An iterator for readable or writable descriptors.",
        "virtio-queue/chain.rs tail",
    );
    let extracted_chain = format!("{chain_head}\n{chain_tail}\n");
    fs::write(out_dir.join("extracted_virtio_chain.rs"), extracted_chain)
        .expect("write extracted_virtio_chain.rs");

    // 2. Verbatim upstream `virtio-queue/src/queue.rs` (AvailIter::new wrap check)
    let queue_path = repo_root.join("third_party/vm-virtio/virtio-queue/src/queue.rs");
    println!("cargo:rerun-if-changed={}", queue_path.display());
    let queue_raw = fs::read_to_string(&queue_path)
        .expect("read third_party/vm-virtio/virtio-queue/src/queue.rs")
        .replace("\r\n", "\n");

    let avail_iter_slice = extract_unique_slice(
        &queue_raw,
        "pub struct AvailIter<'b, M>",
        "/// Goes back one position in the available descriptor chain offered by the driver.",
        "virtio-queue/queue.rs AvailIter::new",
    );
    let extracted_avail = format!("{avail_iter_slice}\n}}\n");
    fs::write(out_dir.join("extracted_virtio_avail.rs"), extracted_avail)
        .expect("write extracted_virtio_avail.rs");

    // 3. Verbatim upstream `firecracker/src/vmm/src/rate_limiter/mod.rs` (`gcd`, `BucketReduction`, `TokenBucket`)
    let rl_path = repo_root.join("third_party/firecracker/src/vmm/src/rate_limiter/mod.rs");
    println!("cargo:rerun-if-changed={}", rl_path.display());
    let rl_raw = fs::read_to_string(&rl_path)
        .expect("read third_party/firecracker/src/vmm/src/rate_limiter/mod.rs")
        .replace("\r\n", "\n");

    let tb_slice = extract_unique_slice(
        &rl_raw,
        "const NANOSEC_IN_ONE_MILLISEC: u64 = 1_000_000;",
        "/// Enum that describes the type of token used.",
        "firecracker/rate_limiter/mod.rs TokenBucket",
    );
    fs::write(out_dir.join("extracted_token_bucket.rs"), tb_slice)
        .expect("write extracted_token_bucket.rs");
}
