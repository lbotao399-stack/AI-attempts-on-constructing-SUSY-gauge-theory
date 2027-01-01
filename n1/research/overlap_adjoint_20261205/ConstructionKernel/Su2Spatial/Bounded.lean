import Su2Spatial.Dense

/-! Transfer small errors for bounded coefficients from the product law
to an observable dominated by a positive density. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem coefficient_bound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {w : X → ℝ} {z : X → ℂ} {q : X → Y} {M K η : ℝ}
    (hw : Integrable w ν) (h1 : ∫ x, w x ∂ν = 1) (hp : ∀ x, 0 ≤ w x)
    (hz : Integrable z ν) (hb : ∀ x, ‖z x‖ ≤ w x * K)
    (hK : 0 ≤ K) (hη : 0 < η) (hq : Measurable q)
    {f g : Y → ℂ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, ‖f x‖ ≤ M) (bg : ∀ x, ‖g x‖ ≤ M) :
    ‖(∫ x, f (q x) * z x ∂ν) - ∫ x, g (q x) * z x ∂ν‖ ≤
      (η + (2*M) * (∫ x in q ⁻¹' {y | η ≤ ‖f y - g y‖}, w x ∂ν))*K := by
  let A := q ⁻¹' {y | η ≤ ‖f y - g y‖}
  have hA : MeasurableSet A := (measurableSet_le measurable_const (hf.sub hg).norm).preimage hq
  have hm (x : X) : ‖f (q x)*z x - g (q x)*z x‖ ≤
      (η * w x + (2*M) * A.indicator w x) * K := by
    rw [← sub_mul,norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hK
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h]
      have le : ‖f (q x) - g (q x)‖ ≤ 2*M :=
        (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (bf _) (bg _))
      exact (mul_le_mul_of_nonneg_right le (hp x)).trans
        (le_add_of_nonneg_left (mul_nonneg hη.le (hp x)))
    · rw [Set.indicator_of_not_mem h,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (hp x)
  have hfi := hz.bdd_mul (hf.comp hq).aestronglyMeasurable ⟨M,fun x => bf (q x)⟩
  have hgi := hz.bdd_mul (hg.comp hq).aestronglyMeasurable ⟨M,fun x => bg (q x)⟩
  dsimp only [Function.comp_apply] at hfi hgi
  rw [← MeasureTheory.integral_sub hfi hgi]
  apply (norm_integral_le_integral_norm _).trans
  have hi := (hw.const_mul η).add ((hw.indicator hA).const_mul (2*M))
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.mul_const K) (Eventually.of_forall hm)).trans
  rw [integral_mul_const,integral_add' (hw.const_mul η) ((hw.indicator hA).const_mul (2*M)),
    integral_const_mul,integral_const_mul,integral_indicator hA,h1,mul_one]

end Thermal.Su2Construction
end
