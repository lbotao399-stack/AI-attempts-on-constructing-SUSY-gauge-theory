-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

/-- Pointwise support of a signed scalar under a likelihood in [1,R].
    The extremizer takes R on the positive part and 1 on its complement. -/
theorem likelihood_support_point (x R w : ℝ) (h₀ : 1 ≤ w) (h₁ : w ≤ R) :
    w*x ≤ x+(R-1)*max x 0 ∧
      (if 0 < x then R else 1)*x = x+(R-1)*max x 0 := by
  by_cases hx : 0 < x
  · rw [if_pos hx, max_eq_left hx.le]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right h₁ hx.le]
    · ring
  · rw [if_neg hx, max_eq_right (le_of_not_gt hx)]
    simp only [mul_zero, add_zero, one_mul, and_true]
    simpa using mul_le_mul_of_nonpos_right h₀ (le_of_not_gt hx)

/-- Each coarse output loses precisely the common mass of the pushed
    positive and negative parts in the support of the likelihood interval. -/
theorem october_likelihood_support_loss {c f : Side} {G : Gauge}
    (S : StepData c f) (β : ℝ) (h : S.IsKernel β G)
    (F : Config G f → ℝ) (hf : Integrable F (prior G f)) (R : ℝ) (V : Config G c) :
    let p := S.push β (fun U => max (F U) 0) V
    let n := S.push β (fun U => max (-F U) 0) V
    S.push β (fun U => F U+(R-1)*max (F U) 0) V -
      (S.push β F V+(R-1)*max (S.push β F V) 0) = (R-1)*min p n := by
  dsimp only
  have hp : Integrable (fun U => max (F U) 0) (prior G f) := hf.pos_part
  have hn : Integrable (fun U => max (-F U) 0) (prior G f) := hf.neg_part
  have diff : S.push β F V = S.push β (fun U => max (F U) 0) V -
      S.push β (fun U => max (-F U) 0) V := by
    unfold StepData.push
    rw [← integral_sub (S.push_slice h V _ hp) (S.push_slice h V _ hn)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [smul_eq_mul]
    have hx : F U = max (F U) 0 - max (-F U) 0 := by
      rcases le_total 0 (F U) with hh | hh
      · rw [max_eq_left hh, max_eq_right (neg_nonpos.mpr hh), sub_zero]
      · rw [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), zero_sub, neg_neg]
    linear_combination S.density β U V * hx
  have lin : S.push β (fun U => F U+(R-1)*max (F U) 0) V =
      S.push β F V + (R-1)*S.push β (fun U => max (F U) 0) V := by
    unfold StepData.push
    rw [← integral_const_mul, ← integral_add (S.push_slice h V F hf)
        ((S.push_slice h V _ hp).const_mul _)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [smul_eq_mul]
    ring
  rw [lin, diff]
  rcases le_total (S.push β (fun U => max (F U) 0) V)
      (S.push β (fun U => max (-F U) 0) V) with hh | hh
  · rw [max_eq_right (sub_nonpos.mpr hh), min_eq_left hh]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hh), min_eq_right hh]
    ring

/-- The support value is attained by a Borel likelihood, even if the
    integrable signed source has only an almost everywhere measurable version. -/
theorem likelihood_greatest {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → ℝ) (hf : Integrable F μ) (R : ℝ) (hr : 1 ≤ R) :
    IsGreatest {y : ℝ | ∃ w : α → ℝ, Measurable w ∧
      (∀ x, 1 ≤ w x ∧ w x ≤ R) ∧ y = ∫ x, w x * F x ∂μ}
      (∫ x, F x + (R-1)*max (F x) 0 ∂μ) := by
  let g := hf.aestronglyMeasurable.mk F
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : F =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  let w : α → ℝ := fun x => if 0 < g x then R else 1
  have hw : Measurable w := Measurable.ite (measurableSet_lt measurable_const hg)
    measurable_const measurable_const
  have hb (x : α) : 1 ≤ w x ∧ w x ≤ R := by
    unfold w
    split <;> exact ⟨by order, by order⟩
  constructor
  · refine ⟨w, hw, hb, integral_congr_ae ?_⟩
    filter_upwards [he] with x hx
    rw [hx]
    exact (likelihood_support_point (g x) R (w x) (hb x).1 (hb x).2).2.symm
  · intro y hy
    obtain ⟨v,hv,bv,rfl⟩ := hy
    have hprod : Integrable (fun x => v x * F x) μ := by
      apply hf.bdd_mul hv.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x =>
        (Real.norm_of_nonneg (by linarith [(bv x).1] : 0 ≤ v x)).trans_le (bv x).2
    exact integral_mono hprod (hf.add (hf.pos_part.const_mul _))
      fun x => (likelihood_support_point (F x) R (v x) (bv x).1 (bv x).2).1

/-- Summed loss of optimized signed response under the actual October push. -/
theorem october_integrated_likelihood_loss {c f : Side} {G : Gauge}
    (S : StepData c f) (β : ℝ) (h : S.IsKernel β G)
    (F : Config G f → ℝ) (hf : Integrable F (prior G f)) (R : ℝ) :
    (∫ U, F U+(R-1)*max (F U) 0 ∂prior G f) -
    (∫ V, S.push β F V+(R-1)*max (S.push β F V) 0 ∂prior G c) =
    (R-1)*∫ V, min (S.push β (fun U => max (F U) 0) V)
      (S.push β (fun U => max (-F U) 0) V) ∂prior G c := by
  have hi : Integrable (fun U => F U+(R-1)*max (F U) 0) (prior G f) :=
    hf.add (hf.pos_part.const_mul (R-1))
  have hj := S.push_integrable h F hf
  have hk : Integrable (fun V => S.push β F V+(R-1)*max (S.push β F V) 0) (prior G c) :=
    hj.add (hj.pos_part.const_mul (R-1))
  rw [← S.push_integral h _ hi, ← integral_sub (S.push_integrable h _ hi) hk, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (october_likelihood_support_loss S β h F hf R)

#print axioms likelihood_support_point
#print axioms october_likelihood_support_loss
#print axioms likelihood_greatest
#print axioms october_integrated_likelihood_loss
end OctoberRecovery
