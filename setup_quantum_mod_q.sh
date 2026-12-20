#!/usr/bin/env bash
set -euo pipefail

PROJECT="${1:-$HOME/quantum-mod-q}"
echo "==> Creating project at: $PROJECT"
mkdir -p "$PROJECT/QuantumModQ" "$PROJECT/scripts" "$PROJECT/fixtures" "$PROJECT/.github/workflows"
cd "$PROJECT"

# Install elan on macOS/Linux if not on Android Termux
if [ -z "${TERMUX_VERSION:-}" ] && ! command -v elan >/dev/null 2>&1; then
  if command -v curl >/dev/null 2>&1; then
    echo "==> Installing elan (Lean 4 toolchain manager)..."
    curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
    export PATH="$HOME/.elan/bin:$PATH"
  fi
elif [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

cat <<'EOF' > lean-toolchain
leanprover/lean4:v4.24.0
EOF

cat <<'EOF' > .gitignore
.lake/
__pycache__/
*.pyc
.DS_Store
EOF

cat <<'EOF' > lakefile.toml
name = "quantum-mod-q"
version = "0.1.0"
defaultTargets = ["QuantumModQ"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "v4.24.0"

[[lean_lib]]
name = "QuantumModQ"

[[lean_lib]]
name = "QEC"
roots = ["QuantumModQ.QEC"]

[[lean_lib]]
name = "PQC"
roots = ["QuantumModQ.PQC"]
EOF

cat <<'EOF' > QuantumModQ.lean
import QuantumModQ.Core
import QuantumModQ.Stabilizer
import QuantumModQ.ModalAndDynamics
import QuantumModQ.QZK
import QuantumModQ.BalancedTernary
import QuantumModQ.QutritQZK
import QuantumModQ.LatticeQZK
EOF

cat <<'EOF' > QuantumModQ/Core.lean
import Mathlib

namespace QuantumModQ

abbrev Phase (R : Type*) (n : ℕ) := Fin n → R × R

def symp {R : Type*} [CommRing R] {n : ℕ} (u v : Phase R n) : R :=
  ∑ i, ((u i).1 * (v i).2 - (u i).2 * (v i).1)

theorem symp_self {R : Type*} [CommRing R] {n : ℕ} (u : Phase R n) :
    symp u u = 0 := by
  simp [symp, sub_self]

theorem symp_antisymm {R : Type*} [CommRing R] {n : ℕ} (u v : Phase R n) :
    symp u v = -symp v u := by
  simp [symp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

structure Pauli (R : Type*) (n : ℕ) where
  phase : R
  vec : Phase R n

def pauliMul {R : Type*} [CommRing R] {n : ℕ} (a b : Pauli R n) : Pauli R n :=
  { phase := a.phase + b.phase + ∑ i, (a.vec i).2 * (b.vec i).1
    vec := fun i => ((a.vec i).1 + (b.vec i).1, (a.vec i).2 + (b.vec i).2) }

end QuantumModQ
EOF

cat <<'EOF' > QuantumModQ/Stabilizer.lean
import QuantumModQ.Core

namespace QuantumModQ

def commutes {R : Type*} [CommRing R] {n : ℕ} (a b : Pauli R n) : Prop :=
  symp a.vec b.vec = 0

def IsIsotropic {R : Type*} [CommRing R] {n : ℕ} (gens : List (Pauli R n)) : Prop :=
  ∀ a ∈ gens, ∀ b ∈ gens, commutes a b

abbrev ZModStabilizer (q n : ℕ) := List (Pauli (ZMod q) n)
abbrev FieldStabilizer (p k n : ℕ) [Fact p.Prime] := List (Pauli (GaloisField p k) n)

end QuantumModQ
EOF

cat <<'EOF' > QuantumModQ/ModalAndDynamics.lean
import QuantumModQ.Core

namespace QuantumModQ

structure ModalState (R : Type*) [Zero R] (d : ℕ) where
  amp : Fin d → R
  nonzero : ∃ i, amp i ≠ 0

def Possible {R : Type*} [Zero R] {d : ℕ} (ψ : ModalState R d) (i : Fin d) : Prop :=
  ψ.amp i ≠ 0

abbrev Evol (R : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) R

def step {R : Type*} [CommRing R] {d : ℕ} (U : Evol R d) (v : Fin d → R) : Fin d → R :=
  U.mulVec v

def evolve {R : Type*} [CommRing R] {d : ℕ} (U : Evol R d) : ℕ → (Fin d → R) → (Fin d → R)
  | 0, v => v
  | t + 1, v => evolve U t (step U v)

end QuantumModQ
EOF

cat <<'EOF' > QuantumModQ/QZK.lean
import QuantumModQ.Core
import QuantumModQ.ModalAndDynamics

namespace QuantumModQ

structure Protocol (R : Type*) (d : ℕ) (Statement Witness Msg : Type*) where
  rel : Statement → Witness → Prop
  commit : Statement → Witness → Msg
  check : Statement → Msg → R → Bool
  sim : Statement → R → Msg

def Complete {R : Type*} {d : ℕ} {S W M : Type*}
    (P : Protocol R d S W M) : Prop :=
  ∀ x w c, P.rel x w → P.check x (P.commit x w) c = true

def SpecialSound {R : Type*} {d : ℕ} {S W M : Type*}
    (P : Protocol R d S W M) (extract : S → M → R → R → W) : Prop :=
  ∀ x m c₁ c₂,
    c₁ ≠ c₂ →
    P.check x m c₁ = true →
    P.check x m c₂ = true →
    P.rel x (extract x m c₁ c₂)

def HVZK {R : Type*} {d : ℕ} {S W M : Type*}
    (P : Protocol R d S W M) (equiv : (M × R) → (M × R) → Prop) : Prop :=
  ∀ x w c, P.rel x w → equiv (P.commit x w, c) (P.sim x c, c)

end QuantumModQ
EOF

cat <<'EOF' > QuantumModQ/BalancedTernary.lean
import QuantumModQ.Core

namespace QuantumModQ

inductive Trit where
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

namespace Trit

def toZMod3 : Trit → ZMod 3
  | neg => -1
  | zero => 0
  | pos => 1

def ofZMod3 (x : ZMod 3) : Trit :=
  match x.val with
  | 0 => zero
  | 1 => pos
  | _ => neg

def tneg : Trit → Trit
  | neg => pos
  | zero => zero
  | pos => neg

def tmul : Trit → Trit → Trit
  | neg, neg => pos
  | neg, pos => neg
  | pos, neg => neg
  | pos, pos => pos
  | _, _ => zero

theorem roundtrip (t : Trit) : ofZMod3 t.toZMod3 = t := by
  cases t <;> decide

theorem toZMod3_neg (t : Trit) : (tneg t).toZMod3 = -t.toZMod3 := by
  cases t <;> decide

theorem toZMod3_mul (a b : Trit) : (tmul a b).toZMod3 = a.toZMod3 * b.toZMod3 := by
  cases a <;> cases b <;> decide

end Trit

def wordToZMod {k : ℕ} (w : Fin k → Trit) : ZMod (3 ^ k) :=
  ∑ i : Fin k,
    (match w i with
     | .neg => (-1 : ZMod (3 ^ k))
     | .zero => 0
     | .pos => 1) * (3 : ZMod (3 ^ k)) ^ (i : ℕ)

end QuantumModQ
EOF

cat <<'EOF' > QuantumModQ/QutritQZK.lean
import QuantumModQ.Core
import QuantumModQ.Stabilizer
import QuantumModQ.BalancedTernary
import QuantumModQ.QZK

namespace QuantumModQ

abbrev QutritPauli := Pauli (ZMod 3) 1

def qutritX : QutritPauli := { phase := 0, vec := fun _ => (1, 0) }
def qutritZ : QutritPauli := { phase := 0, vec := fun _ => (0, 1) }

theorem qutrit_XZ_noncomm : ¬ commutes qutritX qutritZ := by
  simp [commutes, symp, qutritX, qutritZ]

def qutritLinearProto (r : ZMod 3) :
    Protocol (ZMod 3) 3 (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3 × ZMod 3) where
  rel x w := x.2 = x.1 * w
  commit x w := (x.1 * r, r + w)
  check x m c := decide (x.1 * m.2 = m.1 + x.2) && decide (c = c)
  sim x _ := (x.2, 0)

theorem qutritLinear_complete (r : ZMod 3) :
    Complete (qutritLinearProto r) := by
  intro x w c hrel
  simp [qutritLinearProto, mul_add]
  exact hrel.symm

end QuantumModQ
EOF

cat <<'EOF' > QuantumModQ/LatticeQZK.lean
import QuantumModQ.Core
import QuantumModQ.BalancedTernary
import QuantumModQ.QZK

namespace QuantumModQ

def IsBalancedShort {q n : ℕ} (v : Fin n → ZMod q) : Prop :=
  ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1

def tritVecToZMod {q n : ℕ} (v : Fin n → Trit) : Fin n → ZMod q :=
  fun i =>
    match v i with
    | .neg => -1
    | .zero => 0
    | .pos => 1

theorem tritVec_isBalancedShort {q n : ℕ} (v : Fin n → Trit) :
    IsBalancedShort (tritVecToZMod (q := q) v) := by
  intro i
  cases v i <;> simp [tritVecToZMod]

structure LatticeStmt (q m n : ℕ) where
  A : Matrix (Fin m) (Fin n) (ZMod q)
  t : Fin m → ZMod q

structure LatticeMsg (q m n : ℕ) where
  commitW : Fin m → ZMod q
  respZ : Fin n → ZMod q

def latticeVerify {q m n : ℕ} [DecidableEq (ZMod q)]
    (x : LatticeStmt q m n) (msg : LatticeMsg q m n) (c : ZMod q) : Bool :=
  decide (x.A.mulVec msg.respZ = msg.commitW + c • x.t)

theorem lattice_linear_complete {q m n : ℕ} [DecidableEq (ZMod q)]
    (x : LatticeStmt q m n) (s y : Fin n → ZMod q) (c : ZMod q)
    (hrel : x.t = x.A.mulVec s) :
    latticeVerify x { commitW := x.A.mulVec y, respZ := y + c • s } c = true := by
  unfold latticeVerify
  rw [decide_eq_true_iff]
  simp [hrel, Matrix.mulVec_add, Matrix.mulVec_smul]

def latticeExtract {q n : ℕ} [Fact q.Prime]
    (z₁ z₂ : Fin n → ZMod q) (c₁ c₂ : ZMod q) : Fin n → ZMod q :=
  (c₁ - c₂)⁻¹ • (z₁ - z₂)

theorem lattice_special_soundness {q m n : ℕ} [Fact q.Prime] [DecidableEq (ZMod q)]
    (x : LatticeStmt q m n) (w : Fin m → ZMod q)
    (z₁ z₂ : Fin n → ZMod q) (c₁ c₂ : ZMod q)
    (hc : c₁ ≠ c₂)
    (h₁ : latticeVerify x { commitW := w, respZ := z₁ } c₁ = true)
    (h₂ : latticeVerify x { commitW := w, respZ := z₂ } c₂ = true) :
    x.t = x.A.mulVec (latticeExtract z₁ z₂ c₁ c₂) := by
  unfold latticeVerify at h₁ h₂
  rw [decide_eq_true_iff] at h₁ h₂
  have hdiff : x.A.mulVec (z₁ - z₂) = (c₁ - c₂) • x.t := by
    rw [Matrix.mulVec_sub, h₁, h₂, sub_smul]
    abel
  unfold latticeExtract
  rw [Matrix.mulVec_smul, hdiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_smul]

end QuantumModQ
EOF

cat <<'EOF' > QuantumModQ/QEC.lean
import QuantumModQ.Core
import QuantumModQ.Stabilizer

namespace QuantumModQ

def syndrome {R : Type*} [CommRing R] {n : ℕ}
    (gens : List (Pauli R n)) (err : Pauli R n) : List R :=
  gens.map fun g => symp err.vec g.vec

def Undetected {R : Type*} [CommRing R] {n : ℕ}
    (gens : List (Pauli R n)) (err : Pauli R n) : Prop :=
  ∀ s ∈ syndrome gens err, s = 0

structure StabilizerCode (R : Type*) [CommRing R] (n : ℕ) where
  gens : List (Pauli R n)
  isotropic : IsIsotropic gens
  decode : List R → Pauli R n

def Corrects {R : Type*} [CommRing R] {n : ℕ}
    (C : StabilizerCode R n) (errors : Set (Pauli R n)) : Prop :=
  ∀ e ∈ errors, (C.decode (syndrome C.gens e)).vec = e.vec

end QuantumModQ
EOF

cat <<'EOF' > QuantumModQ/PQC.lean
import QuantumModQ.Core
import QuantumModQ.LatticeQZK

namespace QuantumModQ

structure LatticeKEM (q : ℕ) (PK SK CT SS : Type*) where
  keygen : Unit → PK × SK
  encaps : PK → CT × SS
  decaps : SK → CT → SS

def KEMCorrect {q : ℕ} {PK SK CT SS : Type*} (K : LatticeKEM q PK SK CT SS) : Prop :=
  let (pk, sk) := K.keygen ()
  let (ct, ss) := K.encaps pk
  K.decaps sk ct = ss

structure LatticeSig (q : ℕ) (PK SK Msg Sig : Type*) where
  keygen : Unit → PK × SK
  sign : SK → Msg → Sig
  verify : PK → Msg → Sig → Bool

def SigComplete {q : ℕ} {PK SK Msg Sig : Type*}
    (S : LatticeSig q PK SK Msg Sig) : Prop :=
  ∀ m : Msg,
    let (pk, sk) := S.keygen ()
    S.verify pk m (S.sign sk m) = true

end QuantumModQ
EOF

cat <<'EOF' > scripts/gen_lattice_fixtures.py
#!/usr/bin/env python3
"""Generate deterministic SIS/LWE-style lattice QZK fixtures over ZMod q."""
import json
import random
from pathlib import Path

def mat_vec_mod(A, v, q):
    return [sum(a * x for a, x in zip(row, v)) % q for row in A]

def gen_fixture(q=3, m=4, n=6, seed=42):
    rng = random.Random(seed)
    A = [[rng.randrange(q) for _ in range(n)] for _ in range(m)]
    s = [rng.choice([-1, 0, 1]) % q for _ in range(n)]
    y = [rng.randrange(q) for _ in range(n)]
    c = rng.randrange(1, q)
    t = mat_vec_mod(A, s, q)
    w = mat_vec_mod(A, y, q)
    z = [(y[i] + c * s[i]) % q for i in range(n)]
    assert mat_vec_mod(A, z, q) == [(w[i] + c * t[i]) % q for i in range(m)]
    return {
        "q": q, "m": m, "n": n, "seed": seed,
        "A": A, "s_balanced_mod_q": s, "t": t,
        "commitW": w, "challenge": c, "respZ": z, "verified": True,
    }

if __name__ == "__main__":
    out_dir = Path("fixtures")
    out_dir.mkdir(exist_ok=True)
    fixtures = [
        gen_fixture(q=3, m=4, n=6, seed=42),
        gen_fixture(q=5, m=4, n=6, seed=99),
        gen_fixture(q=3, m=8, n=8, seed=808),
    ]
    out_path = out_dir / "lattice_qzk.json"
    out_path.write_text(json.dumps(fixtures, indent=2))
    print(f"Wrote {len(fixtures)} verified fixtures to {out_path}")
EOF
chmod +x scripts/gen_lattice_fixtures.py

cat <<'EOF' > scripts/audit_axioms.lean
import QuantumModQ

#print axioms QuantumModQ.symp_self
#print axioms QuantumModQ.symp_antisymm
#print axioms QuantumModQ.Trit.roundtrip
#print axioms QuantumModQ.Trit.toZMod3_neg
#print axioms QuantumModQ.Trit.toZMod3_mul
#print axioms QuantumModQ.qutrit_XZ_noncomm
#print axioms QuantumModQ.tritVec_isBalancedShort
#print axioms QuantumModQ.lattice_linear_complete
#print axioms QuantumModQ.lattice_special_soundness
EOF

cat <<'EOF' > scripts/check_all.sh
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
EOF
chmod +x scripts/check_all.sh

cat <<'EOF' > .github/workflows/verify.yml
name: Verify QuantumModQ

on:
  push:
    branches: [ main ]
  pull_request:
    branches: [ main ]

jobs:
  verify:
    runs-on: ubuntu-latest
    strategy:
      fail-fast: false
      matrix:
        mode: [core, qec, pqc]
    steps:
      - name: Checkout repository
        uses: actions/checkout@v4

      - name: Set up Python
        uses: actions/setup-python@v5
        with:
          python-version: "3.11"

      - name: Install elan (Lean 4)
        run: |
          curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> $GITHUB_PATH

      - name: Fetch Mathlib cache
        run: lake exe cache get

      - name: Run isolated mode (${{ matrix.mode }})
        run: bash scripts/check_all.sh ${{ matrix.mode }}
EOF

# Generate fixtures and initialize git
python3 scripts/gen_lattice_fixtures.py

if [ ! -d .git ]; then
  git init -b main
fi
git add .
git commit -m "Initial quantum-mod-q scaffold with isolated QEC/PQC, QZK, balanced ternary, and CI" || true

# Fetch Mathlib cache and run core build if lake is available
if command -v lake >/dev/null 2>&1; then
  echo "==> Fetching Mathlib cache and running core check..."
  lake exe cache get
  bash scripts/check_all.sh core
else
  echo "==> Done! Ready to push to GitHub (lake not present locally)."
fi

echo "==> Project ready at: $PROJECT"
echo " List files with: ls -la $PROJECT"
