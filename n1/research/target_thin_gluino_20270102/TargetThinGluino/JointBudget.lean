import TargetThinGluino.LocalDensity
import TargetThinVolume.Numerator

/-! Absolute contact costs are moments of the undivided original density, with the original vacuum used once. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinNull TargetThinVolume

def variation (β : ℝ) (c : SU2 → ℝ) (F : Observable N) : ℝ :=
  ∫ U, ‖density β c F U‖ ∂gaugeMeasure (N*2)

theorem variation_nonneg (F : Observable N) : 0 ≤ variation β c F :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem le_variation (F : Observable N) : ‖latticeIntegral β c F‖ ≤ variation β c F :=
  norm_integral_le_integral_norm (density β c F)

def sumCost (β : ℝ) (c : SU2 → ℝ) (P W : Stencil N) : ℝ :=
  ∑ j, variation β c (bySlot P W j)

theorem contact_budget (hc : IsCutoff c) {i : Component N} {P W : Stencil N}
    (hP : ∀ u ∈ P, Tame u) (hW : ∀ u ∈ W, Tame u)
    {r : ℕ} (hd : ∀ U, wilsonWeight β c U ≠ 0 → distant i W U r) :
    variation β c (correction i P W) ≤ penalty r * sumCost β c P W := by
  let f := fun (j : Component N) (U : Links N) => ‖density β c (bySlot P W j) U‖
  have h : ∀ j, Integrable (f j) (gaugeMeasure (N * 2)) :=
    fun j => (density_integrable hc β (slot_tame hP hW j)).norm
  have z : Integrable (fun U => ∑ j, f j U) (gaugeMeasure (N*2)) :=
    integrable_finsetSum _ fun j _ => h j
  calc
    _ ≤ ∫ U, penalty r * ∑ j, f j U ∂gaugeMeasure (N*2) :=
      integral_mono (density_integrable hc β (correction_tame hP hW i)).norm
        (z.const_mul _) (fun U => point_bound hc U i P W (hd U))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => h j)]
      rfl

theorem normalized (hc : IsCutoff c) {i : Component N} {P W : Stencil N}
    (hP : ∀ u ∈ P, Tame u) (hW : ∀ u ∈ W, Tame u)
    {r : ℕ} (hd : ∀ U, wilsonWeight β c U ≠ 0 → distant i W U r) :
    ‖expectation β c (correction i P W)‖ ≤
      penalty r * (sumCost β c P W / ‖vacuum N β c‖) := by
  change ‖latticeIntegral β c (correction i P W) / vacuum N β c‖ ≤ _
  rw [norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((le_variation _).trans (contact_budget hc hP hW hd)) (norm_nonneg _)

end
end TargetThinGluino

#print axioms TargetThinGluino.variation
#print axioms TargetThinGluino.variation_nonneg
#print axioms TargetThinGluino.le_variation
#print axioms TargetThinGluino.sumCost
#print axioms TargetThinGluino.contact_budget
#print axioms TargetThinGluino.normalized
