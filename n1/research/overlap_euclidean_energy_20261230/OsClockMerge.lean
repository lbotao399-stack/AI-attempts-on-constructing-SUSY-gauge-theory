import OsClock

/-!
# Composition of the positive heat kernel and the regularized group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem positive_heat_continuous {s : ℝ≥0} (hs : 0 < s) : Continuous (heatPoint s) := by
  apply Complex.continuous_ofReal.comp
  exact continuous_norm.rpow_const (fun _ => Or.inr (NNReal.coe_le_coe.mpr hs.le))

theorem merge : MergeClaim := by
  intro H _ _ _ P U _ g s hs e t v
  rw [g.regularized,e,cfc_mul _ _ (P 1) (clock_continuous t).continuousOn
    (positive_heat_continuous hs).continuousOn,(cfc_commute_cfc _ _ (P 1)).eq,
    ContinuousLinearMap.mul_apply]

#print axioms OsReflection.positive_heat_continuous
#print axioms OsReflection.merge
end OsReflection
