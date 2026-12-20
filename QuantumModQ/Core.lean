import Mathlib

namespace QuantumModQ

abbrev Phase (R : Type*) (n : ℕ) := Fin n → R × R

def symp {R : Type*} [CommRing R] {n : ℕ} (u v : Phase R n) : R :=
  ∑ i, ((u i).1 * (v i).2 - (u i).2 * (v i).1)

theorem symp_self {R : Type*} [CommRing R] {n : ℕ} (u : Phase R n) :
    symp u u = 0 := by
  unfold symp
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

theorem symp_antisymm {R : Type*} [CommRing R] {n : ℕ} (u v : Phase R n) :
    symp u v = -symp v u := by
  unfold symp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

structure Pauli (R : Type*) (n : ℕ) where
  phase : R
  vec : Phase R n

def pauliMul {R : Type*} [CommRing R] {n : ℕ} (a b : Pauli R n) : Pauli R n :=
  { phase := a.phase + b.phase + ∑ i, (a.vec i).2 * (b.vec i).1
    vec := fun i => ((a.vec i).1 + (b.vec i).1, (a.vec i).2 + (b.vec i).2) }

end QuantumModQ
