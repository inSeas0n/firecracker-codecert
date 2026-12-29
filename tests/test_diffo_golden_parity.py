#!/usr/bin/env python3
"""Diffo C3/A end-to-end Lean-to-Rust (112) & Lean-to-C11 (16) golden-vector parity & live mutant controls."""

from __future__ import annotations

import copy
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

from scripts.run_cve_reintro import run_c11_seccomp_in_wsl_tar

REPO_ROOT = Path(__file__).resolve().parent.parent


def _check_lean_vs_receipts(golden_doc: dict, rust_receipt: dict, c11_receipt: dict) -> list[str]:
    errors: list[str] = []
    vectors = golden_doc.get("vectors", [])
    accept_count = sum(1 for v in vectors if v.get("lean_accept") is True)
    reject_count = sum(1 for v in vectors if v.get("lean_accept") is False)
    rust_count = sum(1 for v in vectors if v.get("engine") == "rust")
    c11_count = sum(1 for v in vectors if v.get("engine") == "c11")

    for v in vectors:
        if bool(v.get("lean_accept")) != bool(v.get("expected_accept")):
            errors.append(f"lean_vs_expected_drift:{v.get('id')}")
    if len(vectors) != int(golden_doc.get("total_vectors", -1)):
        errors.append("total_vectors_count_mismatch")
    if accept_count != int(golden_doc.get("accept_vectors", -1)):
        errors.append("accept_vectors_count_mismatch")
    if reject_count != int(golden_doc.get("reject_vectors", -1)):
        errors.append("reject_vectors_count_mismatch")
    if int(rust_receipt.get("checked_vectors", -1)) != rust_count:
        errors.append("rust_receipt_checked_mismatch")
    if int(rust_receipt.get("matched_vectors", -1)) != rust_count:
        errors.append("rust_receipt_matched_mismatch")
    if float(rust_receipt.get("pearson_r", 0.0)) != 1.0:
        errors.append("rust_receipt_pearson_drift")
    if rust_receipt.get("passed") is not True or rust_receipt.get("zero_day_embargo_triggered") is not False:
        errors.append("rust_receipt_not_clean")
    if int(c11_receipt.get("checked_vectors", -1)) != c11_count:
        errors.append("c11_receipt_checked_mismatch")
    if int(c11_receipt.get("matched_vectors", -1)) != c11_count:
        errors.append("c11_receipt_matched_mismatch")
    if c11_receipt.get("passed") is not True or c11_receipt.get("kernel_seccomp_install_smoke") is not True:
        errors.append("c11_receipt_not_clean")
    return errors


def _run_live_cargo_parity(golden_path: Path) -> subprocess.CompletedProcess[str]:
    cargo_bin = shutil.which("cargo")
    assert cargo_bin is not None, "cargo binary required for live Rust parity check"
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["CARGO_NET_OFFLINE"] = "true"
    env["CARGO_BUILD_JOBS"] = "4"
    env["RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_RUSTC_WRAPPER"] = ""
    env["FIRECRACKER_CODECERT_GOLDEN_JSON"] = str(golden_path.resolve())
    env.pop("FIRECRACKER_CODECERT_PARITY_RECEIPT", None)
    return subprocess.run(
        [
            cargo_bin,
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(REPO_ROOT / "rust_harness" / "Cargo.toml"),
            "--test",
            "golden_vectors_parity",
            "--",
            "--nocapture",
            "--test-threads=1",
        ],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=360,
        check=False,
    )


def test_diffo_lean_emit_lf_byte_equality_and_dual_engine_live_parity() -> None:
    """Verify bit-exact `emit_golden_vectors --stdout` LF parity AND 112 Rust + 16 C11 live parity."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    rust_receipt_path = REPO_ROOT / "artifacts" / "rust_parity_receipt.json"
    c11_receipt_path = REPO_ROOT / "artifacts" / "c11_parity_receipt.json"
    assert golden_path.is_file() and rust_receipt_path.is_file() and c11_receipt_path.is_file()

    disk_bytes = golden_path.read_bytes()
    assert b"\r" not in disk_bytes, "CR byte detected in artifacts/golden_vectors.json"
    assert disk_bytes.endswith(b"}\n") and not disk_bytes.endswith(b"}\n\n")

    if shutil.which("lake"):
        env = os.environ.copy()
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        env["ELAN_NO_UPDATE"] = "1"
        emit_proc = subprocess.run(
            ["lake", "exe", "emit_golden_vectors", "--stdout"],
            cwd=str(REPO_ROOT / "lean"),
            env=env,
            capture_output=True,
            timeout=120,
            check=False,
        )
        assert emit_proc.returncode == 0, f"emit_golden_vectors failed: {emit_proc.stderr}"
        assert emit_proc.stdout.replace(b"\r\n", b"\n") == disk_bytes

    lean_doc = json.loads(disk_bytes.decode("utf-8"))
    rust_out = json.loads(rust_receipt_path.read_text(encoding="utf-8"))
    c11_out = json.loads(c11_receipt_path.read_text(encoding="utf-8"))

    assert lean_doc["total_vectors"] == 128
    assert lean_doc["accept_vectors"] == 64
    assert lean_doc["reject_vectors"] == 64
    assert lean_doc["rust_vectors"] == 112
    assert lean_doc["c11_vectors"] == 16
    assert _check_lean_vs_receipts(lean_doc, rust_out, c11_out) == []

    if shutil.which("cargo") and (REPO_ROOT / "third_party" / "vm-memory").is_dir():
        proc = _run_live_cargo_parity(golden_path)
        assert proc.returncode == 0, f"Live Rust parity failed:\n{proc.stdout}\n{proc.stderr}"

    c11_rc, c11_stdout = run_c11_seccomp_in_wsl_tar(
        REPO_ROOT / "c_seccomp_harness" / "seccomp_bpf_parity.c",
        golden_json_path=golden_path,
        mode="parity",
    )
    assert c11_rc == 0 and '"passed":true' in c11_stdout, f"Live C11 parity failed:\n{c11_stdout}"


def test_diffo_planted_mutation_negative_controls_must_fail(tmp_path: Path) -> None:
    """Live tampered-mutant controls for BOTH Rust (`V001`) and WSL2 C11 (`V097`):
    flipping BOTH `lean_accept` and `expected_accept` MUST fail with `FAIL_PARITY_MISMATCH`
    plus explicit live engine verdict (`rust=true` / `c11=true`)."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    rust_receipt_path = REPO_ROOT / "artifacts" / "rust_parity_receipt.json"
    c11_receipt_path = REPO_ROOT / "artifacts" / "c11_parity_receipt.json"
    lean_doc = json.loads(golden_path.read_text(encoding="utf-8"))
    rust_out = json.loads(rust_receipt_path.read_text(encoding="utf-8"))
    c11_out = json.loads(c11_receipt_path.read_text(encoding="utf-8"))

    # 1. Receipt-level drift check
    drift_doc = copy.deepcopy(lean_doc)
    drift_doc["vectors"][0]["lean_accept"] = not bool(drift_doc["vectors"][0]["lean_accept"])
    assert any("lean_vs_expected_drift" in e for e in _check_lean_vs_receipts(drift_doc, rust_out, c11_out))

    # 2. Live Rust mutant control: flip BOTH lean_accept and expected_accept on V001
    rust_mut = copy.deepcopy(lean_doc)
    assert rust_mut["vectors"][0]["id"] == "V001" and rust_mut["vectors"][0]["lean_accept"] is True
    rust_mut["vectors"][0]["lean_accept"] = False
    rust_mut["vectors"][0]["expected_accept"] = False
    rust_mut_path = tmp_path / "tampered_rust_golden.json"
    rust_mut_path.write_text(json.dumps(rust_mut) + "\n", encoding="utf-8", newline="\n")
    assert hashlib.sha256(rust_mut_path.read_bytes()).hexdigest() != hashlib.sha256(golden_path.read_bytes()).hexdigest()

    if shutil.which("cargo") and (REPO_ROOT / "third_party" / "vm-memory").is_dir():
        proc = _run_live_cargo_parity(rust_mut_path)
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        assert proc.returncode != 0
        assert "FAIL_PARITY_MISMATCH" in combined and "rust=true" in combined

    # 3. Live C11 mutant control: flip BOTH lean_accept and expected_accept on V097 (c11 allow_read)
    c11_mut = copy.deepcopy(lean_doc)
    v97 = next(v for v in c11_mut["vectors"] if v["id"] == "V097")
    assert v97["engine"] == "c11" and v97["lean_accept"] is True
    v97["lean_accept"] = False
    v97["expected_accept"] = False
    c11_mut_path = tmp_path / "tampered_c11_golden.json"
    c11_mut_path.write_text(json.dumps(c11_mut, indent=2) + "\n", encoding="utf-8", newline="\n")

    rc_c11, out_c11 = run_c11_seccomp_in_wsl_tar(
        REPO_ROOT / "c_seccomp_harness" / "seccomp_bpf_parity.c",
        golden_json_path=c11_mut_path,
        mode="parity",
    )
    assert rc_c11 != 0
    assert "FAIL_PARITY_MISMATCH" in out_c11 and "c11=true" in out_c11
