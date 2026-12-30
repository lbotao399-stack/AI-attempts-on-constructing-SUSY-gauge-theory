import BalanceData

/-!
# The pure-sector hypotheses needed for the odd locality implication
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance

def Cyclic (T : Theory) : Prop :=
  ∀ v k, ∀ s > 0, ∃ w ∈ T.localVectors,
    ‖(T.U.energy k (v - w) : T.H)‖ < s

def Odd (T : Theory) : Prop :=
  ∀ V W, T.par V = -V → T.par W = -W → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = -(T.field W g * T.field V f)

def Claim : Prop :=
  ∀ {T : Theory}, Seed T → Data T → (∀ x, T.U.trans x T.Ω = T.Ω) →
    (∀ v, (∀ x, T.U.trans x v = v) → v ∈ Submodule.span ℂ {(T.Ω : T.H)}) →
    Cyclic T → Odd T

#print axioms OddLocal.Cyclic
#print axioms OddLocal.Odd
#print axioms OddLocal.Claim
end OddLocal
