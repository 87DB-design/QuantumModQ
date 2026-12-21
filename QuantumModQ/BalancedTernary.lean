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

-- *///∆π°//ADBe-sign/∆π\\ *///Property of B.A.S./ Bean Applied Sciences//*
namespace QuantumModQ

/-- Scaled integer quantization into balanced ternary signs `{-1, 0, 1}` with deadband `db`. -/
def quantizeScaledTrit (val deadband : ℤ) : ℤ :=
  if val > deadband then 1
  else if val < -deadband then -1
  else 0

theorem quantizeScaledTrit_bounds (val deadband : ℤ) :
    quantizeScaledTrit val deadband = -1 ∨
    quantizeScaledTrit val deadband = 0 ∨
    quantizeScaledTrit val deadband = 1 := by
  unfold quantizeScaledTrit
  by_cases h1 : val > deadband
  · simp [h1]
  · by_cases h2 : val < -deadband
    · simp [h1, h2]
    · simp [h1, h2]

end QuantumModQ
-- *///∆π°//ADBe-sign/∆π\\ *///Property of B.A.S./ Bean Applied Sciences//*
