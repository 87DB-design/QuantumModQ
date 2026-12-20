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
