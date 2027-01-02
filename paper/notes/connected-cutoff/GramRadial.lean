import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth radial profiles at a boundary. The quotient u'(y)/(2y) extends
smoothly through the origin by integrating u'' on the segment from 0 to y. -/

set_option autoImplicit false
noncomputable section
namespace Paper.ConnectedCutoff
open Set Filter MeasureTheory
open scoped Topology ContDiff

private def gramAverage (k : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, t ^ k * g (x * t)

private theorem gramAverage_deriv (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : ℝ) : HasDerivAt (gramAverage k g) (gramAverage (k+1) (deriv g) x) x := by
  obtain ⟨hd, hc⟩ := contDiff_infty_iff_deriv.mp hg
  let F := fun (y t : ℝ) => t ^ k * g (y * t)
  let G := fun (y t : ℝ) => t ^ (k+1) * deriv g (y * t)
  have hF (y : ℝ) : Continuous (F y) :=
    (continuous_id.pow k).mul (hg.continuous.comp (continuous_const.mul continuous_id))
  have hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2) :=
    (continuous_snd.pow (k+1)).mul (hc.continuous.comp (continuous_fst.mul continuous_snd))
  let S := Metric.closedBall x 1
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn hG.continuousOn
  have hGx : Continuous (G x) :=
    (continuous_id.pow (k+1)).mul (hc.continuous.comp (continuous_const.mul continuous_id))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioc (0:ℝ) 1)) (F:=F) (F':=G) (s:=S) (bound:=fun _ => C)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable)
    (hF x).integrableOn_Ioc hGx.aestronglyMeasurable ?_
    (integrable_const C) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro y hy
    exact hC (y,t) ⟨hy,ht.1.le,ht.2⟩
  · refine Eventually.of_forall fun t y _ => ?_
    have h := ((hd (y*t)).hasDerivAt.comp y ((hasDerivAt_id' y).mul_const t)).const_mul (t^k)
    unfold G
    rw [show t ^ (k+1) * deriv g (y*t) = t^k * (deriv g (y*t) * (1*t)) by ring]
    exact h

private theorem gramAverage_smooth (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (gramAverage k g) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing k g with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (gramAverage_deriv k hg x).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun x => (gramAverage_deriv k hg x).differentiableAt, by simp, ?_⟩
    rw [show deriv (gramAverage k g) = gramAverage (k+1) (deriv g) from
      funext fun x => (gramAverage_deriv k hg x).deriv]
    exact ih _ (contDiff_infty_iff_deriv.mp hg).2

private def gramNext (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  gramAverage 0 (deriv (deriv u)) y / 2

private theorem gramNext_smooth {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (gramNext u) :=
  (gramAverage_smooth 0
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hu).2).2).div_const 2

private theorem gram_odd {u : ℝ → ℝ} (he : Function.Even u) (y : ℝ) :
    deriv u (-y) = -deriv u y := by
  have h := deriv_comp_neg u y
  rw [show (fun x => u (-x)) = u from funext he] at h
  rw [h, neg_neg]

private theorem gramNext_apply {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (he : Function.Even u)
    {y : ℝ} (hy : y ≠ 0) : gramNext u y = (y⁻¹ * deriv u y) / 2 := by
  have h0 := gram_odd he 0
  rw [neg_zero] at h0
  have hz : deriv u 0 = 0 := by linarith
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hu).2
  simp only [gramNext, gramAverage, pow_zero, one_mul]
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_mul_left _ hy,
    mul_zero, mul_one, intervalIntegral.integral_deriv_eq_sub (fun z _ => hd z)
      (hc.continuous.intervalIntegrable 0 y), hz, sub_zero, smul_eq_mul]

private theorem gramNext_even {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (he : Function.Even u) :
    Function.Even (gramNext u) := by
  intro y
  by_cases hy : y = 0
  · simp [hy]
  rw [gramNext_apply hu he (neg_ne_zero.mpr hy), gramNext_apply hu he hy,
    gram_odd he y, inv_neg, neg_mul_neg]

private theorem gramNext_right {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (he : Function.Even u)
    (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun t => u (Real.sqrt t)) (gramNext u (Real.sqrt x)) (Ici 0) x := by
  have hpos (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun t => u (Real.sqrt t)) (gramNext u (Real.sqrt y)) y := by
    rw [gramNext_apply hu he (Real.sqrt_pos.mpr hy).ne',
      show (Real.sqrt y)⁻¹ * deriv u (Real.sqrt y) / 2 =
        deriv u (Real.sqrt y) * (1 / (2 * Real.sqrt y)) by
          rw [one_div, mul_inv, div_eq_mul_inv]
          ring]
    exact ((contDiff_infty_iff_deriv.mp hu).1 (Real.sqrt y)).hasDerivAt.comp y
      (Real.hasDerivAt_sqrt hy.ne')
  rcases hx.eq_or_lt with h | h
  · subst x
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun y hy => (hpos y hy).differentiableAt.differentiableWithinAt)
      (hu.continuous.comp Real.continuous_sqrt).continuousWithinAt self_mem_nhdsWithin ?_
    have hc : ContinuousWithinAt (gramNext u ∘ Real.sqrt) (Ioi 0) 0 :=
      ((gramNext_smooth hu).continuous.comp Real.continuous_sqrt).continuousWithinAt
    refine hc.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hpos y hy).deriv.symm
  · exact (hpos x h).hasDerivWithinAt

/-- A smooth even function descends through the square map with continuous
right derivatives of every order, including the endpoint. -/
theorem gram_radial {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (he : Function.Even u) :
    ∃ f : ℕ → ℝ → ℝ, (∀ x, 0 ≤ x → f 0 x = u (Real.sqrt x)) ∧
      (∀ n, ContinuousOn (f n) (Ici 0)) ∧
      (∀ n x, 0 ≤ x → HasDerivWithinAt (f n) (f (n+1) x) (Ici 0) x) := by
  let v := fun n : ℕ => gramNext^[n] u
  have hs (n : ℕ) : ContDiff ℝ ∞ (v n) ∧ Function.Even (v n) := by
    induction n with
    | zero => exact ⟨hu,he⟩
    | succ n ih =>
      rw [show v (n+1) = gramNext (v n) from Function.iterate_succ_apply' gramNext n u]
      exact ⟨gramNext_smooth ih.1, gramNext_even ih.1 ih.2⟩
  refine ⟨fun n x => v n (Real.sqrt x), fun _ _ => rfl,
    fun n => ((hs n).1.continuous.comp Real.continuous_sqrt).continuousOn, ?_⟩
  intro n x hx
  change HasDerivWithinAt (fun t => v n (Real.sqrt t)) (v (n+1) (Real.sqrt x)) (Ici 0) x
  rw [show v (n+1) = gramNext (v n) from Function.iterate_succ_apply' gramNext n u]
  exact gramNext_right (hs n).1 (hs n).2 x hx

end Paper.ConnectedCutoff
