# BugInjection M3: `virtio-queue` Nested Indirect Descriptor Bypass

- **Target:** `third_party/vm-virtio/virtio-queue/src/chain.rs` (`switch_to_indirect_table`)
- **Patch:** `patches/m03_virtio_allow_nested_indirect.diff`
- **Canonical Witness Token:** `WITNESS_M3_VIRTIO_ALLOW_NESTED_INDIRECT`
- **Lean Disproof:** `BugInjection.Mutants.M3_VirtioAllowNestedIndirect.buggy_not_safe` (`0 sorry`)
- **Mechanism:** Removes `if self.is_indirect { return Err(Error::InvalidIndirectDescriptor); }`,
  admitting nested `VRING_DESC_F_INDIRECT` tables in violation of OASIS VirtIO 1.2 §2.7.5.3.1.
