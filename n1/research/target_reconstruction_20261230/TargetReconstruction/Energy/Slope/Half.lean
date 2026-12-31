import TargetReconstruction.Energy.Slope.Lift

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Half.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 Uniform one-sided integral bound after a change of the real
coupling. The initial endpoint has zero measure. No upper Lipschitz
constant or differentiability of the change of variable is needed. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

def rayCap (k len : ℝ) :=
  (k/2) ^ (-3/4 : ℝ) * ∫ x : ℝ in (0 : ℝ)..len, x ^ (-3/4 : ℝ)

theorem ray_nonneg {k len : ℝ} (hk : 0 < k) (hd : 0 ≤ len) : 0 ≤ rayCap k len :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (intervalIntegral.integral_nonneg hd (fun _ hx => Real.rpow_nonneg hx.1 _))

theorem ray_bound {k d len : ℝ} {a : ℂ} {ξ : ℝ → ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (le : d ≤ len)
    (lo : ∀ x ∈ Ioc 0 d, k*x ≤ 2 * ‖(ξ x : ℂ)-a‖) :
    (∫ x in (0 : ℝ)..d, weight a (ξ x)) ≤ rayCap k len := by
  have i : ∀ L : ℝ, IntervalIntegrable (fun x : ℝ => x ^ (-3/4 : ℝ)) volume 0 L :=
    fun L => intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le ?_
    ((i d).const_mul ((k/2) ^ (-3/4 : ℝ)))).trans ?_
  · rw [uIoc_of_le hd]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ weight a (ξ x) from Real.rpow_nonneg (norm_nonneg _) _),
      weight, ← Real.mul_rpow (by linarith : 0 ≤ k / 2) hx.1.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) hx.1)
      (by linarith [lo x hx]) (by norm_num : (-3/4 : ℝ) ≤ 0)
  · have q : 0 ≤ (k/2) ^ (-3/4 : ℝ) := by positivity
    rw [intervalIntegral.integral_const_mul]
    change |rayCap k d| ≤ _
    rw [abs_of_nonneg (ray_nonneg hk hd)]
    unfold rayCap
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
      le_rfl hd le (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact Real.rpow_nonneg hx.1.le _) (i len)) q

structure Stretch (l r k a b : ℝ) (ξ : ℝ → ℝ) : Prop where
  into : MapsTo ξ (Icc a b) (Icc l r)
  cont : ContinuousOn ξ (Icc a b)
  sep : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → k*(y-x) ≤ ξ y - ξ x

theorem stretch_id {l r k a b : ℝ} (hk : k ≤ 1) (hl : l ≤ a) (hr : b ≤ r) :
    Stretch l r k a b id := by
  refine ⟨Icc_subset_Icc hl hr, continuousOn_id, fun x _ y _ xy => ?_⟩
  exact mul_le_of_le_one_left (sub_nonneg.mpr xy) hk

end SlopeSelection
