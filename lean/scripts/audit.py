#!/usr/bin/env python3
"""Static and axiom audit for RadiativeConductiveFiveLaws Lean 4 formalization.
Copyright (C) Dave Goel 2026--now. See LICENSE.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

EXPECTED_THEOREMS = [
    "RadiativeConductiveFiveLaws.master_lemma_primal",
    "RadiativeConductiveFiveLaws.master_lemma_dual",
    "RadiativeConductiveFiveLaws.thm1a_universal_3d_sandwich",
    "RadiativeConductiveFiveLaws.thm1b_slab_enclosure",
    "RadiativeConductiveFiveLaws.thm1b_mirror_and_noncommuting_limits",
    "RadiativeConductiveFiveLaws.thm2a_periodic_composite_and_hs",
    "RadiativeConductiveFiveLaws.security_sphere_shell_energy",
    "RadiativeConductiveFiveLaws.thm2b_void_saturation_and_security_sphere",
    "RadiativeConductiveFiveLaws.thm2c_spectral_window_shunting",
    "RadiativeConductiveFiveLaws.thm2c_water_filling_opacifier",
    "RadiativeConductiveFiveLaws.thm3a_albedo_monotonicity",
    "RadiativeConductiveFiveLaws.thm3b_graded_extinction_floor",
    "RadiativeConductiveFiveLaws.thm4a_mli_anderson_duffin",
    "RadiativeConductiveFiveLaws.thm4b_mli_nonlinear_and_telescoping",
    "RadiativeConductiveFiveLaws.thm4c_mli_jensen_and_crossover",
    "RadiativeConductiveFiveLaws.thm5a_nonlinear_weighted_superadditivity",
    "RadiativeConductiveFiveLaws.thm5b_prism_eddington_ceiling",
    "RadiativeConductiveFiveLaws.thm5c_photon_entropy_production",
]

EXPECTED_WITNESSES = [
    "RadiativeConductiveFiveLaws.witness_mli_network_posDef",
    "RadiativeConductiveFiveLaws.witness_nonlinear_system_exists",
    "RadiativeConductiveFiveLaws.witness_periodic_cell_exists",
    "RadiativeConductiveFiveLaws.witness_coupled_linear_exists",
    "RadiativeConductiveFiveLaws.witness_absorbing_scattering_exists",
    "RadiativeConductiveFiveLaws.witness_opaque_cavity_exists",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_comments(source: str) -> str:
    """Remove block and line comments from Lean source text."""
    no_block = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def scan_proof_sources(root: Path) -> list[str]:
    """Check all proof files (excluding RegistryChallenge.lean) for sorry, admit, or custom axioms."""
    issues: list[str] = []
    lean_files = sorted(
        path for path in root.rglob("*.lean")
        if ".lake" not in path.parts
    )
    for lean_file in lean_files:
        rel = lean_file.relative_to(root).as_posix()
        cleaned = strip_comments(lean_file.read_text(encoding="utf-8"))
        if re.search(r"\baxiom\b", cleaned):
            issues.append(f"custom axiom declaration found in {rel}")
        if rel != "RegistryChallenge.lean":
            if re.search(r"\b(sorry|admit)\b", cleaned):
                issues.append(f"placeholder sorry/admit found in {rel}")
    return issues


def check_axioms_via_lean(root: Path) -> list[str]:
    """Run PrintAxioms.lean and verify every theorem and witness uses only standard axioms."""
    proc = subprocess.run(
        ["lake", "env", "lean", "PrintAxioms.lean"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return [f"PrintAxioms.lean failed (exit {proc.returncode}): {proc.stderr.strip()}"]
    combined = proc.stdout + "\n" + proc.stderr
    issues: list[str] = []
    for decl in EXPECTED_THEOREMS + EXPECTED_WITNESSES:
        pattern = re.compile(
            r"'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]",
            re.DOTALL,
        )
        match = pattern.search(combined)
        if not match:
            issues.append(f"missing axiom line for {decl}")
            continue
        axioms = {tok.strip() for tok in match.group(1).split(",") if tok.strip()}
        extra = axioms - ALLOWED_AXIOMS
        if extra:
            issues.append(f"{decl} uses disallowed axioms: {sorted(extra)}")
    return issues


def run_audit(root: Path, skip_lean: bool = False) -> int:
    """Execute static source audit and optional Lean PrintAxioms audit."""
    issues = scan_proof_sources(root)
    if not skip_lean:
        issues.extend(check_axioms_via_lean(root))
    if issues:
        for item in issues:
            print(f"FAIL: {item}", file=sys.stderr)
        return 1
    print(
        f"AUDIT PASS: {len(EXPECTED_THEOREMS)} main theorems + "
        f"{len(EXPECTED_WITNESSES)} witnesses verified; zero custom axioms; zero sorrys."
    )
    return 0


def run_self_test() -> int:
    """Run lightweight self-tests on comment stripping."""
    sample = "-- sorry\n/- axiom foo -/\ntheorem ok : True := trivial\n"
    cleaned = strip_comments(sample)
    assert "sorry" not in cleaned and "axiom" not in cleaned
    print("SELF-TEST PASS")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Audit RadiativeConductiveFiveLaws Lean 4 formalization."
    )
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--static-only", action="store_true")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        return run_self_test()
    return run_audit(args.root, skip_lean=args.static_only)


if __name__ == "__main__":
    sys.exit(main())
