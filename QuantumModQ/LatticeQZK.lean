import QuantumModQ.Core
import QuantumModQ.BalancedTernary
import QuantumModQ.QZK

namespace QuantumModQ

def IsBalancedShort {q n : ℕ} (v : Fin n → ZMod q) : Prop :=
  ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1

def tritVecToZMod {q n : ℕ} (v : Fin n → Trit) : Fin n → ZMod q :=
  fun i =>
    match v i with
    | .neg  => -1
    | .zero =>  0
    | .pos  =>  1

theorem tritVec_isBalancedShort {q n : ℕ} (v : Fin n → Trit) :
    IsBalancedShort (tritVecToZMod (q := q) v) := by
  intro i
  dsimp [tritVecToZMod]
  cases v i <;> simp

structure LatticeStmt (q m n : ℕ) where
  A : Matrix (Fin m) (Fin n) (ZMod q)
  t : Fin m → ZMod q

structure LatticeMsg (q m n : ℕ) where
  commitW : Fin m → ZMod q
  respZ   : Fin n → ZMod q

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
