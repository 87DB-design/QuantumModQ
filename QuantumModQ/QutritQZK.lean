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

-- *///∆π°//ADBe-sign/∆π\\ *///Property of B.A.S./ Bean Applied Sciences//*
namespace QuantumModQ

/-- Summary of a 4^4 SU(2) Wilson/Polyakov sweep quantized for QZK inspection. -/
structure PolyakovTelemetry where
  latticeL : ℕ
  sweeps : ℕ
  betaScaled : ℤ
  epsScaled : ℤ
  polyakovMeanScaled : ℤ
  polyakovAbsScaled : ℤ
  deadbandScaled : ℤ
  deriving DecidableEq, Repr

def polyakovTrit (t : PolyakovTelemetry) : ℤ :=
  quantizeScaledTrit t.polyakovMeanScaled t.deadbandScaled

theorem polyakovTrit_in_range (t : PolyakovTelemetry) :
    polyakovTrit t = -1 ∨ polyakovTrit t = 0 ∨ polyakovTrit t = 1 := by
  unfold polyakovTrit
  exact quantizeScaledTrit_bounds t.polyakovMeanScaled t.deadbandScaled

end QuantumModQ
-- *///∆π°//ADBe-sign/∆π\\ *///Property of B.A.S./ Bean Applied Sciences//*
