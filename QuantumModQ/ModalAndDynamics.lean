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
