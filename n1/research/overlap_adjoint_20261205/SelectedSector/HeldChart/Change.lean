import HeldChart.Region

/-! A change of real variables between two selected sets gives the same weighted volume, with the original orientation of the density ratio. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {s t : Set (Fin 3 → ℝ)}
    (p : ∀ x ∈ s, admissible x) (q : ∀ y ∈ t, admissible y)
    (hs : MeasurableSet s) (ht : MeasurableSet t)

def weight (s : Set (Fin 3 → ℝ)) := ∫⁻ x in s, ENNReal.ofReal (jac x)

include p q hs ht in
theorem shift_weight (V : SU2) :
    weight (region t s V⁻¹) = weight (region s t V) := by
  have r := region_measurable q hs ht V
  have d := (translate V).differentiable (by simp)
  have i : InjOn (translation V) (region s t V) :=
    inject (fun x hx => (p x hx.2).1) (fun _ hx => (at_pair p q hx).1.2.1)
  unfold weight
  rw [← swap_image p q V,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume r
    (fun x _ => (d x).hasFDerivAt.hasFDerivWithinAt) i]
  apply setLIntegral_congr_fun r
  intro x hx
  have eq := determinant_ratio (at_pair p q hx).1
  have pos := div_pos (jac_positive x) (jac_positive (translation V x))
  dsimp only
  rw [eq, abs_of_pos pos, ← ENNReal.ofReal_mul pos.le,div_mul_cancel₀ _ (jac_positive _).ne']

include q in
theorem region_integral (ht : MeasurableSet t) (V : SU2) :
    weight (region s t V) =
      ∫⁻ x in s, ENNReal.ofReal (jac x) * (link '' t).indicator 1 (link x * V) := by
  have mh : MeasurableSet ((fun x => link x * V) ⁻¹' (link '' t)) := (image_measurable q ht).preimage
    (continuous_link.mul (continuous_const (y := V))).measurable
  unfold weight region
  rw [← setLIntegral_indicator mh]
  apply lintegral_congr
  intro x
  by_cases h : link x * V ∈ link '' t
  · rw [indicator_of_mem h,Pi.one_apply,mul_one]
    exact indicator_of_mem (show x ∈ (fun z => link z * V) ⁻¹' (link '' t) from h) _
  · rw [indicator_of_notMem h,mul_zero]
    exact indicator_of_notMem (show x ∉ (fun z => link z * V) ⁻¹' (link '' t) from h) _

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.weight
#print axioms XuGap.HeldChart.shift_weight
#print axioms XuGap.HeldChart.region_integral
