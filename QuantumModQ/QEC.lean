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
