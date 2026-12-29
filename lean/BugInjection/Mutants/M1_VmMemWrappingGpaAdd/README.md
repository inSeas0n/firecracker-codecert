# BugInjection M1: `vm-memory` Wrapping `GuestAddress::checked_add`

- **Target:** `third_party/vm-memory/src/address.rs` (`impl_address_ops!::checked_add`)
- **Patch:** `patches/m01_vmmem_wrapping_gpa_add.diff`
- **Canonical Witness Token:** `WITNESS_M1_VMMEM_WRAPPING_GPA_ADD`
- **Lean Disproof:** `BugInjection.Mutants.M1_VmMemWrappingGpaAdd.buggy_not_safe` (`0 sorry`)
- **Mechanism:** Replaces overflow-checked `self.0.checked_add(other).map($T)` with
  `Some($T(self.0.wrapping_add(other)))`, allowing `u64::MAX - 15 + 32` to wrap back into
  mapped guest RAM at `GuestAddress(16)` and bypass `GuestMemoryBackend::checked_offset`.
