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
