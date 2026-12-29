#!/usr/bin/env python3
"""Comprehensive verification & audit test suite for FirecrackerCodeCert v1.0.0."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

from scripts.audit_live_firecracker import run_live_audit
from scripts.build_comparator import (
    collect_challenge_theorems,
    collect_file_sha256,
    compute_comparator_hash,
)
from scripts.pin_upstream import EXPECTED_CORE_BYTES, EXPECTED_CORE_SHA, build_pins
from scripts.run_cve_reintro import lf_sha256
from scripts.run_cve_reintro import run_self_test as run_reintro_self_test
from scripts.trust_audit import run_boundary_audit
from scripts.trust_audit import run_self_tests as run_trust_self_tests

REPO_ROOT = Path(__file__).resolve().parent.parent

ALLOWED_PUBLIC_CODECERT_SLUGS: frozenset[str] = frozenset(
    {
        "firecracker-codecert",
        "libcrux-codecert",
        "wasmtime-codecert",
        "rustls-codecert",
        "hyper-codecert",
    }
)

# Build workstation/temp path leak regex from split raw literals so this file never false-triggers.
_PATH_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]+(?:"
    + "Users"
    + r"|"
    + "Antigravity"
    + r")|"
    + "AppData"
    + r"[/\\]+"
    + "Local"
    + r"[/\\]+"
    + "Temp"
    + r"|/mnt/[a-z]/"
    + "Users"
    + r"|/home/[^/\s]+/\.cache)",
    re.IGNORECASE,
)
_SLUG_RE = re.compile(r"\b[a-z0-9_-]+-codecert\b")


def test_constellation_core_vendor_pin_exact() -> None:
    vendor = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    pin_path = REPO_ROOT / "artifacts" / "constellation_core_pin.json"
    assert vendor.is_file() and pin_path.is_file()
    raw = vendor.read_bytes().replace(b"\r\n", b"\n")
    digest = hashlib.sha256(raw).hexdigest()
    assert len(raw) == EXPECTED_CORE_BYTES
    assert digest == EXPECTED_CORE_SHA

    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    assert pin["sha256"] == EXPECTED_CORE_SHA
    assert pin["bytes"] == EXPECTED_CORE_BYTES
    assert pin["excluded_from_tier1"] is True


def test_upstream_three_repo_pin_matches_disk() -> None:
    pin_path = REPO_ROOT / "artifacts" / "upstream_pin.json"
    assert pin_path.is_file()
    disk = json.loads(pin_path.read_text(encoding="utf-8"))
    assert len(disk["upstreams"]) == 3
    names = {u["name"] for u in disk["upstreams"]}
    assert names == {"vm-memory", "vm-virtio", "firecracker"}

    if all((REPO_ROOT / "third_party" / n).is_dir() for n in names):
        live_up, live_core = build_pins(REPO_ROOT)
        assert disk == live_up
        core_disk = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
        assert core_disk == live_core


def test_trust_audit_self_tests_and_dual_tcb_boundary() -> None:
    st = run_trust_self_tests()
    assert st["ok"] is True
    assert st["passed"] == st["total"] and st["total"] >= 26

    live = run_boundary_audit(REPO_ROOT)
    assert live["ok"] is True
    assert live["anti_goodhart_vendor_excluded"] is True
    assert live["four_strata_project_owned"]["tier1_pct_project_owned"] <= 5.0
    assert live["four_strata_project_owned"]["transitive_tier1_pct_project_owned"] <= 5.0
    assert live["four_strata_project_owned"]["partition_sum_exact"] is True
    assert live["security_scans"]["lean_holes_found"] == {}
    assert live["security_scans"]["rust_unsafe_found"] == {}
    assert live["security_scans"]["rust_missing_forbid_unsafe"] == []
    assert live["security_scans"]["c_forbidden_calls_found"] == {}
    assert live["security_scans"]["python_forbidden_calls_found"] == {}

    disk_path = REPO_ROOT / "artifacts" / "trust_boundary_report.json"
    assert disk_path.is_file()
    disk = json.loads(disk_path.read_text(encoding="utf-8"))
    assert disk["tier1_spec_loc"] == live["tier1_spec_loc"]
    assert disk["project_owned_loc"] == live["project_owned_loc"]
    assert disk["full_repo_loc"] == live["full_repo_loc"]
    assert disk["ok"] is True


def test_verify_axioms_and_challenge_guard_msgs_ceiling() -> None:
    va_path = REPO_ROOT / "lean" / "VerifyAxioms.lean"
    ch_path = REPO_ROOT / "lean" / "Challenge.lean"
    va_txt = va_path.read_text(encoding="utf-8")
    ch_txt = ch_path.read_text(encoding="utf-8")

    va_info = [ln.strip() for ln in va_txt.splitlines() if ln.strip().startswith("/-- info: '")]
    ch_info = [ln.strip() for ln in ch_txt.splitlines() if ln.strip().startswith("/-- info: '")]
    assert len(va_info) >= 40
    assert len(ch_info) >= 35

    for ln in va_info + ch_info:
        assert "Classical.choice" not in ln
        assert "Quot.sound" not in ln
        assert "sorryAx" not in ln
        assert "ofReduceBool" not in ln
        assert "does not depend on any axioms" in ln or "depends on axioms: [propext]" in ln

    ch_examples = len(re.findall(r"^example\b", ch_txt, re.MULTILINE))
    ch_pins = len(re.findall(r"^#print axioms\s+", ch_txt, re.MULTILINE))
    assert ch_examples == ch_pins == len(ch_info)


def test_lowercase_negative_controls_genuine_kernel_refutations() -> None:
    neg_dir = REPO_ROOT / "lean" / "neg"
    assert neg_dir.is_dir()
    # Case-sensitive NTFS check: zero uppercase Neg*.lean files
    uppercase_negs = [p.name for p in neg_dir.glob("*.lean") if p.name.startswith("Neg")]
    assert uppercase_negs == []

    neg_files = sorted(p for p in neg_dir.glob("*.lean") if p.name.startswith("neg_"))
    assert len(neg_files) == 6

    if shutil.which("lake"):
        env = os.environ.copy()
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        env["ELAN_NO_UPDATE"] = "1"
        for nf in neg_files:
            proc = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", str(nf)],
                cwd=str(REPO_ROOT / "lean"),
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            comb = (proc.stdout or "") + "\n" + (proc.stderr or "")
            assert proc.returncode != 0, f"{nf.name} unexpectedly passed!"
            assert "is false" in comb and ("proved that the proposition" in comb or "tactic 'decide' failed" in comb)
            assert "unknown module prefix" not in comb
            assert "expected token" not in comb


def test_comparator_three_way_mirror_and_hash() -> None:
    p_root = REPO_ROOT / "comparator.json"
    p_sub = REPO_ROOT / "comparator" / "firecracker-codecert.json"
    p_short = REPO_ROOT / "comparator" / "firecracker.json"
    assert p_root.is_file() and p_sub.is_file() and p_short.is_file()

    b_root = p_root.read_bytes()
    assert b"\r" not in b_root
    assert b_root == p_sub.read_bytes() == p_short.read_bytes()

    doc = json.loads(b_root.decode("utf-8"))
    assert doc["solution_module"] == "FirecrackerCodeCert"
    assert doc["permitted_axioms"] == ["propext"]
    assert doc["comparator_hash"] == compute_comparator_hash(REPO_ROOT)
    assert doc["file_sha256"] == collect_file_sha256(REPO_ROOT)
    assert doc["theorem_names"] == collect_challenge_theorems(REPO_ROOT)


def test_cve_reintro_spec_patches_and_receipt() -> None:
    st = run_reintro_self_test()
    assert st["self_test_passed"] is True

    spec = json.loads((REPO_ROOT / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    assert len(spec["cases"]) == 4
    for case in spec["cases"]:
        pf = REPO_ROOT / case["patch"]
        assert pf.is_file()
        assert lf_sha256(pf) == case["patch_sha256"]
        patch_cwd = REPO_ROOT / case["patch_cwd"]
        if patch_cwd.is_dir():
            ap = subprocess.run(
                ["git", "apply", "--check", str(pf.resolve())],
                cwd=str(patch_cwd),
                capture_output=True,
                text=True,
                check=False,
            )
            assert ap.returncode == 0, f"Patch {case['patch']} failed git apply --check: {ap.stderr}"

    rec = json.loads((REPO_ROOT / "artifacts" / "rc_cve_reintro_receipt.json").read_text(encoding="utf-8"))
    assert rec["live_repo_unchanged"] is True
    assert len(rec["cases"]) == 4
    assert all(c["verdict"] == "PASS_BUG_CAUGHT" and c["passed"] is True for c in rec["cases"])


def test_live_audit_and_fail_closed_embargo_latches(tmp_path: Path) -> None:
    # 1. Missing-checkout fail-closed latch
    empty_rep = run_live_audit(tmp_path)
    assert empty_rep["passed"] is False
    assert empty_rep["auto_embargo_latched"] is True
    assert empty_rep["unpatched_findings"] == empty_rep["checks_total"]

    # 2. Live upstream checkout clean check
    if (REPO_ROOT / "third_party" / "vm-memory").is_dir():
        live_rep = run_live_audit(REPO_ROOT)
        assert live_rep["passed"] is True
        assert live_rep["auto_embargo_latched"] is False
        assert live_rep["unpatched_findings"] == 0
        assert live_rep["checks_passed"] == live_rep["checks_total"] == 10

        # 3. Synthetic unpatched guard triggers embargo latch fail-closed
        synth = tmp_path / "synth"
        (synth / "c_seccomp_harness").mkdir(parents=True)
        (synth / "c_seccomp_harness" / "seccomp_bpf_parity.c").write_text(
            "int main(void) { return 0; }\n", encoding="utf-8"
        )
        srep = run_live_audit(synth)
        assert srep["auto_embargo_latched"] is True and srep["unpatched_findings"] > 0


def test_report_theorem_names_and_cross_doc_vector_lock() -> None:
    report_txt = (REPO_ROOT / "docs" / "REPORT.md").read_text(encoding="utf-8")
    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"^#print axioms\s+([A-Za-z0-9_.']+)", va_txt, re.MULTILINE))
    assert len(audited) >= 40

    cited = re.findall(
        r"`((?:FirecrackerCodeCert\.Proofs|FirecrackerCodeCert\.Spec|BugInjection)\.(?:[A-Za-z0-9_]+\.)*[a-z][A-Za-z0-9_']*)`",
        report_txt,
    )
    assert len(cited) >= 15
    for name in cited:
        if name.endswith(".lean"):
            continue
        leaf = name.rsplit(".", 1)[-1]
        if leaf[0].isupper():
            continue
        assert name in audited, f"Theorem `{name}` cited in docs/REPORT.md not pinned in VerifyAxioms.lean"

    # Cross-doc golden vector total lock (128)
    for rel in ("README.md", "llms.txt", "docs/REPORT.md", "formalization.yaml"):
        txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
        assert "128" in txt, f"Expected vector count 128 in {rel}"

    # Size ceilings for Day-0 UX
    assert (REPO_ROOT / "README.md").stat().st_size <= 12288
    assert (REPO_ROOT / "llms.txt").stat().st_size <= 2560


def test_zero_workstation_path_or_embargo_leaks_and_lf_hygiene() -> None:
    # Negative unit test confirming our regex catches JSON-escaped Windows & WSL paths
    sample_win = json.dumps({"repo_root": "C:" + "\\" + "Antigravity" + "\\" + "demo"})
    sample_wsl = json.dumps({"stderr": "/mnt/c/" + "Users" + "/demo/" + "AppData" + "/Local/Temp/x"})
    assert _PATH_LEAK_RE.search(sample_win) is not None
    assert _PATH_LEAK_RE.search(sample_wsl) is not None

    skip = {".git", ".lake", ".pytest_cache", ".ruff_cache", ".venv", "__pycache__", "target", "third_party"}
    for dirpath, dirnames, filenames in os.walk(REPO_ROOT):
        dirnames[:] = [d for d in dirnames if d not in skip]
        for fname in filenames:
            fp = Path(dirpath) / fname
            rel = fp.relative_to(REPO_ROOT).as_posix()
            raw = fp.read_bytes()
            assert b"\r" not in raw, f"CR byte found in {rel}"
            if fp.suffix.lower() in {".md", ".json", ".yaml", ".yml", ".toml", ".cff", ".txt", ".py", ".lean", ".rs", ".c", ".svg"}:
                txt = raw.decode("utf-8")
                if rel != "tests/test_firecracker_codecert.py":
                    assert _PATH_LEAK_RE.search(txt) is None, f"Host/temp path leak in {rel}"
                for slug in _SLUG_RE.findall(txt):
                    assert slug in ALLOWED_PUBLIC_CODECERT_SLUGS, f"Unexpected slug `{slug}` in {rel}"
                assert ("analytica" + ".gg") not in txt.lower(), f"Forbidden domain in {rel}"
                assert ("google " + "research") not in txt.lower(), f"Forbidden attribution in {rel}"
                assert ("anthro" + "pic") not in txt.lower(), f"Forbidden brand in {rel}"


def test_verify_all_deterministic_no_volatile_keys() -> None:
    rep_path = REPO_ROOT / "artifacts" / "verify_all_report.json"
    assert rep_path.is_file()
    doc = json.loads(rep_path.read_text(encoding="utf-8"))
    assert doc["ok"] is True
    assert "elapsed_sec" not in doc and "duration_ms" not in doc
    assert "timestamp" not in doc
