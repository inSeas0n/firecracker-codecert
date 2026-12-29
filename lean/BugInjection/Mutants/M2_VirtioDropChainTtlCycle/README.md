# BugInjection M2: `virtio-queue` Dropped Descriptor Chain TTL Decrement

- **Target:** `third_party/vm-virtio/virtio-queue/src/chain.rs` (`DescriptorChain::next`)
- **Patch:** `patches/m02_virtio_drop_chain_ttl_cycle.diff`
- **Canonical Witness Token:** `WITNESS_M2_VIRTIO_DROP_CHAIN_TTL_CYCLE`
- **Lean Disproof:** `BugInjection.Mutants.M2_VirtioDropChainTtlCycle.buggy_not_safe` (`0 sorry`)
- **Mechanism:** Replaces `self.ttl -= 1;` with `self.ttl = self.queue_size;`, allowing a
  2-cycle split-ring descriptor chain (`0 -> 1 -> 0`) to iterate past `queue_size` without bound.
