import QuantumModQ.Core

namespace QuantumModQ

def commutes {R : Type*} [CommRing R] {n : ℕ} (a b : Pauli R n) : Prop :=
  symp a.vec b.vec = 0

def IsIsotropic {R : Type*} [CommRing R] {n : ℕ} (gens : List (Pauli R n)) : Prop :=
  ∀ a ∈ gens, ∀ b ∈ gens, commutes a b

abbrev ZModStabilizer (q n : ℕ) := List (Pauli (ZMod q) n)
abbrev FieldStabilizer (p k n : ℕ) [Fact p.Prime] := List (Pauli (GaloisField p k) n)

end QuantumModQ
