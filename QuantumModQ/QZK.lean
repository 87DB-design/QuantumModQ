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
