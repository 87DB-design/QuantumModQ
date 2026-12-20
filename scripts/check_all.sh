#!/usr/bin/env bash
set -euo pipefail

MODE="${1:-core}"
case "$MODE" in
  core) TARGET="QuantumModQ" ;;
  qec) TARGET="QEC" ;;
  pqc) TARGET="PQC" ;;
  *)
    echo "Usage: bash scripts/check_all.sh [core|qec|pqc]"
    exit 1
    ;;
esac

echo "[1/5] Enforcing QEC/PQC separation..."
if grep -rnE 'import\s+QuantumModQ\.(QEC|PQC)' QuantumModQ.lean; then
  echo "FAIL: Do not import QEC or PQC in QuantumModQ.lean."
  exit 1
fi
if grep -rnE 'import\s+QuantumModQ\.PQC' QuantumModQ/QEC.lean || \
   grep -rnE 'import\s+QuantumModQ\.QEC' QuantumModQ/PQC.lean; then
  echo "FAIL: QEC and PQC must never import each other."
  exit 1
fi

echo "[2/5] Checking for sorry / admit / native_decide..."
if grep -rnE '\b(sorry|admit|native_decide)\b' QuantumModQ QuantumModQ.lean; then
  echo "FAIL: Forbidden keyword found."
  exit 1
fi

echo "[3/5] Generating lattice QZK fixtures + optional local topfirewall check..."
python3 - <<'PY'
import importlib.util

if importlib.util.find_spec("topfirewall") is not None:
    import topfirewall
    print(f"Loaded local topfirewall: {getattr(topfirewall, '__version__', 'unknown')}")
elif importlib.util.find_spec("bas_topfirewall") is not None:
    import bas_topfirewall
    print("Loaded local bas_topfirewall (verify version is not yanked 1.0.0).")
else:
    print("Note: local topfirewall not on PYTHONPATH; skipping optional hook.")
PY
python3 scripts/gen_lattice_fixtures.py

if command -v lake >/dev/null 2>&1; then
  echo "[4/5] Building isolated target: $TARGET (mode=$MODE)..."
  lake build "$TARGET"
  if [ "$MODE" = "core" ]; then
    echo "[5/5] Auditing core theorem axioms..."
    lake env lean scripts/audit_axioms.lean
  else
    echo "[5/5] Skipping core axiom script for mode=$MODE."
  fi
else
  echo "[4/5] lake not installed here (expected on native Termux)."
  echo "[5/5] Push to GitHub to run isolated Actions jobs."
fi
