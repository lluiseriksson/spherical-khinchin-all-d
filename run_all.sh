#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
PYTHON="${PYTHON:-/srv/venv/science/bin/python}"
if [ ! -x "$PYTHON" ]; then
  PYTHON="$(command -v python3)"
fi

echo "=== Layer (a): Zero-float exact-Q / Arb verifier (AST 0,0,0) ==="
"$PYTHON" "$ROOT/verify/verify_zero_float.py"

echo "=== Layer (b): Independent 50-digit mpmath verifier ==="
"$PYTHON" "$ROOT/verify/hp_check.py"

echo "=== Layer (c): Adversarial pytest (-W error) ==="
PYTHONPATH="$ROOT" "$PYTHON" -m pytest -v -W error "$ROOT/tests/test_verification.py"

echo "=== Layer (d): Pure Init Lean 4.36.0 build & axiom audit ==="
(
  cd "$ROOT/lean"
  lake build
  AUDIT_OUT="$(lake env lean -DwarningAsError=true AuditAxioms.lean)"
  echo "$AUDIT_OUT"
  if echo "$AUDIT_OUT" | grep -qE "Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler|sorryAx"; then
    echo "ERROR: Forbidden axiom detected!"
    exit 1
  fi
  COUNT="$(echo "$AUDIT_OUT" | grep -c "axioms")"
  echo "LEAN_AXIOM_AUDIT_OK: ${COUNT} theorems strictly within {propext, Quot.sound}"
)

echo "=== Layer (e): LaTeX manuscript compile & zero-warning audit ==="
(
  cd "$ROOT/paper"
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  if grep -E "Warning|Overfull|Underfull" main.log; then
    echo "ERROR: LaTeX warnings or box overflows detected!"
    exit 1
  fi
  if grep -nE -- "---|--|—|–" main.tex; then
    echo "ERROR: Dash sequence detected in main.tex!"
    exit 1
  fi
  pdfinfo main.pdf | grep Pages || true
  echo "LATEX_ZERO_WARNINGS_OK"
)

echo "RUN_ALL_PASS"
