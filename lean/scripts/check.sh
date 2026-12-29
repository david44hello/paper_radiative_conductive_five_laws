#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "[1/3] Building Lean 4 library and solution..."
lake build RadiativeConductiveFiveLaws RegistrySolution

echo "[2/3] Auditing source files and verifying standard axioms..."
python3 scripts/audit.py --root "$ROOT"

echo "[3/3] Checking statements against solution with lake comparator..."
lake --no-cache comparator --config=comparator.json

echo "ALL CHECKS PASSED"
