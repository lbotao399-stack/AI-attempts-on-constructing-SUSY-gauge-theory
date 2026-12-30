import OsRealClaim

/-!
# The single contraction at unit time determines the whole heat family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection
namespace HeatPower
variable {T : Theory}

def PowerClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ≥0 → H →L[ℂ] H}, Heat P → ∀ s : ℝ≥0, 0 < s →
      P s = cfc (heatPoint s) (P 1)

#print axioms HeatPower.PowerClaim
end HeatPower
