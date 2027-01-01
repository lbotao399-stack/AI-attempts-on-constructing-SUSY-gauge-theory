import Su2Spatial.Exponential

/-! A uniform estimate on one patch from its disjoint translates.
The tilt is tested on the entire Borel event, without smoothing it. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem packed_tilt {I L J : Type} [Fintype I] [Fintype L]
    (s : Finset J) (f : J → I → L) (hf : ∀ j, Function.Injective (f j))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, f i x ≠ f j y)
    {w : (L → SU2) → ℝ} {C p t : ℝ} (ht : 0 ≤ t)
    (hw : Integrable w (Measure.pi (fun _ => gaugeHaar)))
    (h1 : ∫ U, w U ∂Measure.pi (fun _ : L => gaugeHaar) = 1)
    (hp : ∀ U, 0 ≤ w U) (hb : ∀ U, w U ≤ Real.exp C)
    {A : Set (I → SU2)} (hA : MeasurableSet A)
    (ha : (Measure.pi (fun _ : I => gaugeHaar)).real A ≤ Real.exp (-t))
    (he : ∀ j, (∫ U in (fun U => U ∘ f j) ⁻¹' A, w U
      ∂Measure.pi (fun _ : L => gaugeHaar)) = p) :
    (s.card : ℝ) * (t*p) ≤ C + s.card := by
  let μ := Measure.pi (fun _ : L => gaugeHaar)
  let ν := Measure.pi (fun _ : I => gaugeHaar)
  let g := fun j (U : L → SU2) => A.indicator (fun _ => t) (U ∘ f j)
  have hG (j) : Measurable (g j) :=
    (measurable_const.indicator hA).comp (measurable_pi_lambda _ fun i => measurable_pi_apply (f j i))
  have hB (j) (U) : ‖g j U‖ ≤ t := by
    by_cases h : U ∘ f j ∈ A <;> simp [g,h,abs_of_nonneg ht,ht]
  have hi (j) : Integrable (fun U => g j U * w U) μ :=
    hw.bdd_mul (hG j).aestronglyMeasurable ⟨t,hB j⟩
  have hI (j) : (∫ U, g j U * w U ∂μ) = t*p := by
    have eq : (fun U => g j U * w U) =
        ((fun U => U ∘ f j) ⁻¹' A).indicator (fun U => t * w U) := by
      funext U
      by_cases h : U ∘ f j ∈ A <;> simp [g,h]
    rw [eq,integral_indicator (hA.preimage
      (measurable_pi_lambda _ fun i => measurable_pi_apply (f j i))),integral_const_mul]
    exact congrArg (t * ·) (he j)
  let F := fun U => ∑ j ∈ s, g j U
  have hmeas : Measurable F := s.measurable_sum fun j _ => hG j
  have hmul : Integrable (fun U => F U * w U) μ := by
    simp only [F,Finset.sum_mul]
    exact integrable_finset_sum _ fun j _ => hi j
  have hval : (∫ U, F U * w U ∂μ) = (s.card : ℝ) * (t*p) := by
    simp only [F,Finset.sum_mul]
    rw [integral_finset_sum _ (fun j _ => hi j)]
    simp only [hI,Finset.sum_const,nsmul_eq_mul]
  have hExp : Integrable (fun U => Real.exp (F U)) μ := by
    apply (integrable_const (μ:=μ) (Real.exp (s.card * t))).mono
      hmeas.exp.aestronglyMeasurable
    refine Eventually.of_forall fun U => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_exp]
    simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul (fun j => g j U) t
      (fun j _ => le_trans (le_abs_self _) (hB j U))
  have h := weighted_exponential hw h1 hp hb hmul hExp
  have hx : (∫ U, Real.exp (F U) ∂μ) =
      (1 + ν.real A * (Real.exp t - 1)) ^ s.card := by
    simp only [F,Real.exp_sum]
    exact (patch_product s f hf hd (fun W => Real.exp (A.indicator (fun _ => t) W))).trans
      (congrArg (· ^ s.card) (tilt_integral hA t))
  rw [hval,hx] at h
  have hpos : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  have hu : 1 + ν.real A * (Real.exp t - 1) ≤ Real.exp 1 := by
    have hu' := mul_le_mul ha (sub_le_self (Real.exp t) zero_le_one) hpos (Real.exp_pos (-t)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hu'
    exact (add_le_add_left hu' 1).trans (Real.add_one_le_exp 1)
  rw [← Real.exp_le_exp,Real.exp_add,show Real.exp (s.card:ℝ) = Real.exp 1 ^ s.card by
    rw [← Real.exp_nat_mul,mul_one]]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _)
    (Real.exp_pos _).le)

end Thermal.Su2Construction
end
