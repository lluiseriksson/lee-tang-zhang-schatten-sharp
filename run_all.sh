#!/usr/bin/env bash
set -euo pipefail

PYTHON="${PYTHON:-python3}"
if [ -x "/srv/venv/science/bin/python" ]; then
  PYTHON="/srv/venv/science/bin/python"
fi

echo "=== LAYER 1: Zero-Float Exact-Q Verifier (AST=(0,0,0)) ==="
"$PYTHON" verify/verify_zero_float.py

echo "=== LAYER 2: High-Precision 60/140-Digit mpmath Verifier ==="
"$PYTHON" verify/hp_check.py

echo "=== LAYER 3: Independent pytest -W error Suite ==="
PYTHONPATH=verify "$PYTHON" -m pytest -W error -v verify/test_suite.py

echo "=== LAYER 4: Pure Init-Only Lean 4.36.0 Kernel Proofs ==="
(
  cd lean
  lake build
  echo "--- Verifying zero sorry/admit/native_decide/Classical.choice ---"
  if grep -nE '\b(sorry|admit|native_decide)\b' LeeTangZhangSharp.lean; then
    echo "FORBIDDEN TACTIC FOUND"
    exit 1
  fi
  lean -DwarningAsError=true LeeTangZhangSharp.lean > /tmp/lean_axioms_check.log
  if grep -E 'Classical\.choice|sorryAx|Lean\.ofReduceBool' /tmp/lean_axioms_check.log; then
    echo "FORBIDDEN AXIOM FOUND"
    exit 1
  fi
  rm -f /tmp/lean_axioms_check.log
)

echo "=== LAYER 5: Clean LaTeX Manuscript Build ==="
(
  cd paper
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  if grep -E 'Warning|Overfull|Underfull' main.log; then
    echo "LATEX WARNING OR OVERFULL/UNDERFULL FOUND"
    exit 1
  fi
)

echo "RUN_ALL_PASS"
