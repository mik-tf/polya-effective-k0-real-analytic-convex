#!/usr/bin/env python3
"""
Deterministic crosscheck for polya-effective-k0-real-analytic-convex:
1. Exact rational verification of core assembly and minorant identities (zero floats).
2. C99 build-log parity check for BOTH the standalone zero-libm interval certifier
   (NEEDED = libc.so.6 ONLY, FMA=0, -O0 == -O2, matching archived output SHA-256)
   and the independent -lm Hankel/Morawetz corroborator (FMA=0, -O0 == -O2, matching SHA-256).
3. Standalone Lean 4 axiom audit (44/44 theorems, standard kernel axioms only, zero sorry)
   and independent leanchecker exit-0 record verification.
4. SHA-256 digest verification of all files listed in results/SHA256SUMS.txt.
"""

import hashlib
import re
import sys
from fractions import Fraction
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_exact_rationals() -> None:
    mean = Fraction(9, 25) - Fraction(1, 16)
    assert mean == Fraction(119, 400)
    assert 4 * mean == Fraction(119, 100)
    assert Fraction(47, 200) + Fraction(1, 16) == mean
    assert Fraction(47, 200) + Fraction(1, 16) + Fraction(3, 25) + Fraction(3, 50) == Fraction(191, 400) < Fraction(1, 2)
    assert Fraction(9, 25) ** 2 - Fraction(1, 8) ** 2 - Fraction(3, 25) ** 2 == Fraction(3983, 40000)
    assert Fraction(119, 100) * (1 - Fraction(12, 119)) == Fraction(107, 100)
    assert 3 * Fraction(1, 150) == Fraction(2, 100)
    assert 1 - Fraction(107, 100) + Fraction(2, 100) == Fraction(-1, 20)
    assert Fraction(12, 119) / Fraction(9, 4) == Fraction(16, 357) < Fraction(1, 8)
    assert Fraction(12, 119) / Fraction(10, 4) == Fraction(24, 595) < Fraction(1, 8)
    print("[1/4] Exact rational core identities: PASS (mean=119/400, 4*mean=119/100, offdiag=191/400, net=-1/20)")


def check_c99_log(pdir: Path) -> None:
    log_path = pdir / "code" / "c99_build_check.log"
    cert_path = pdir / "results" / "certify_effective_k0_c99.txt"
    corr_path = pdir / "results" / "verify_effective_k0_hankel_morawetz.txt"
    txt = log_path.read_text(encoding="utf-8")
    assert "NEEDED(-O0)=libc.so.6" in txt, "c99_build_check.log missing NEEDED(-O0)=libc.so.6"
    assert "NEEDED(-O2)=libc.so.6" in txt, "c99_build_check.log missing NEEDED(-O2)=libc.so.6"
    assert "FMA=0" in txt, "c99_build_check.log missing FMA=0"
    assert "-O0 == -O2" in txt, "c99_build_check.log missing -O0 == -O2"
    mc0 = re.search(r"CERT_SHA256\(-O0\)=([0-9a-f]{64})", txt)
    mc2 = re.search(r"CERT_SHA256\(-O2\)=([0-9a-f]{64})", txt)
    assert mc0 and mc2 and mc0.group(1) == mc2.group(1), "Certifier SHA-256 parity mismatch"
    cert_actual = sha256_file(cert_path)
    assert cert_actual == mc2.group(1), f"Archived certifier output hash {cert_actual} != log hash {mc2.group(1)}"

    m0 = re.search(r"(?m)^SHA256\(-O0\)=([0-9a-f]{64})", txt)
    m2 = re.search(r"(?m)^SHA256\(-O2\)=([0-9a-f]{64})", txt)
    assert m0 and m2 and m0.group(1) == m2.group(1), "Corroborator SHA-256 parity mismatch"
    corr_actual = sha256_file(corr_path)
    assert corr_actual == m2.group(1), f"Archived corroborator output hash {corr_actual} != log hash {m2.group(1)}"
    print(f"[2/4] C99 build and parity log: PASS (zero-libm certifier libc.so.6 ONLY, FMA=0, -O0 == -O2, "
          f"cert={cert_actual[:12]}..., corr={corr_actual[:12]}...)")


def check_lean_records(pdir: Path) -> None:
    ax_path = pdir / "lean" / "axioms_check.txt"
    lc_path = pdir / "lean" / "leanchecker.txt"
    ax_txt = ax_path.read_text(encoding="utf-8")
    lc_txt = lc_path.read_text(encoding="utf-8")
    assert "sorryAx" not in ax_txt, "sorryAx found in axioms_check.txt"
    assert "ofReduceBool" not in ax_txt, "native_decide found in axioms_check.txt"
    decls = []
    for ln in ax_txt.splitlines():
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$", ln.strip())
        m_none = re.match(r"^'([^']+)' does not depend on any axioms\s*$", ln.strip())
        if m_dep:
            name = m_dep.group(1)
            axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            assert not bad, f"{name} uses disallowed axioms: {bad}"
            decls.append(name)
        elif m_none:
            decls.append(m_none.group(1))
    assert len(decls) == 44, f"Expected 44 audited Lean declarations, found {len(decls)}"
    assert "EXIT_CODE=0" in lc_txt or "exit 0" in lc_txt.lower(), "leanchecker.txt missing exit 0"
    print(f"[3/4] Lean 4 axiom & leanchecker audit: PASS ({len(decls)}/44 declarations, standard axioms only, leanchecker exit 0)")


def check_sha256sums(pdir: Path) -> None:
    sums_path = pdir / "results" / "SHA256SUMS.txt"
    lines = [ln.strip() for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert lines, "SHA256SUMS.txt is empty"
    checked = 0
    for ln in lines:
        parts = ln.split(None, 1)
        assert len(parts) == 2, f"Malformed SHA256SUMS line: {ln}"
        expected, rel = parts[0], parts[1].lstrip("*")
        target = pdir / rel
        assert target.is_file(), f"Missing hashed file: {rel}"
        actual = sha256_file(target)
        assert actual == expected, f"SHA-256 mismatch for {rel}: {actual} != {expected}"
        checked += 1
    print(f"[4/4] SHA-256 manifest verification: PASS ({checked}/{checked} files verified)")


def main() -> int:
    pdir = Path(__file__).resolve().parent.parent
    check_exact_rationals()
    check_c99_log(pdir)
    check_lean_records(pdir)
    check_sha256sums(pdir)
    print("ALL CROSSCHECK GATES PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
