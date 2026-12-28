import LocalWeight

/-!
# Sharp scale separation for the radial error in four dimensions
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite axisBlocks)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeInverseSum (liftFreq radius)
open XuGap.MagneticSpin947 (Spin)
variable {n : ℕ} [NeZero n] {A : Config n} {δ D : ℝ}
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_comparison liftFreq_radius_pos invRadius invRadius_nonneg)
variable {M R : ℝ}

open XuGap.ActualNativeInverseSum (liftFreq_inj radius_mem box inverse_radius_box)

theorem inside_shell (n : ℕ) [NeZero n] (p : 0 < R) :
    (∑ y ∈ (univ : Finset (FlatSite n)).filter (fun y => siteRadius y ≤ R),
      (siteRadius y)⁻¹^2) ≤ 80*R^2 := by
  let S := (univ : Finset (FlatSite n)).filter (fun y => siteRadius y ≤ R)
  have a : S.image liftFreq ⊆ ActualNativeInverseSum.box ⌊R⌋₊ := by
    intro z h
    obtain ⟨y,b,rfl⟩ := mem_image.mp h
    exact (radius_mem _ _).mpr (Nat.le_floor (mem_filter.mp b).2)
  have t : (∑ y ∈ S, invRadius (liftFreq y)) ≤ 80*(⌊R⌋₊:ℝ)^2 := by
    rw [←sum_image (fun _ _ _ _ e => liftFreq_inj e)]
    exact (sum_le_sum_of_subset_of_nonneg a (fun z _ _ => invRadius_nonneg z)).trans
      (inverse_radius_box _)
  simp only [inv_pow,siteRadius]
  exact t.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.floor_le p.le) 2) (by norm_num))

theorem shell_estimate (p : 0 < R) (w : FlatSite n → ℝ) (a : ∀ y, 0 ≤ w y)
    (b : ∀ y, w y ≤ M) {V : ℝ} (l : (∑ y, (w y)^2) = V^2) :
    (∑ y, ((siteRadius y)⁻¹ * w y)^2) ≤ 80*R^2*M^2 + R⁻¹^2*V^2 := by
  classical
  rw [←sum_filter_add_sum_filter_not univ (fun y : FlatSite n => siteRadius y ≤ R)]
  apply add_le_add
  · refine le_trans (sum_le_sum (fun y _ => show ((siteRadius y)⁻¹ * w y)^2 ≤
      (siteRadius y)⁻¹^2*M^2 by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (a y) (b y) 2) (sq_nonneg _))) ?_
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (inside_shell n p) (sq_nonneg _)
  · refine le_trans (sum_le_sum (fun y h => show ((siteRadius y)⁻¹ * w y)^2 ≤ R⁻¹^2*(w y)^2 by
      have e := lt_of_not_ge (mem_filter.mp h).2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (inv_nonneg.mpr (siteRadius_nonneg y)) (by simpa only [one_div] using one_div_le_one_div_of_le p e.le) 2) (sq_nonneg _))) ?_
    rw [←mul_sum,←l]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)

theorem radial_l2 (p : 0 < R) (w : FlatSite n → ℝ) (a : ∀ y, 0 ≤ w y)
    (b : ∀ y, w y ≤ M) {V K : ℝ} (l : (∑ y, (w y)^2) = V^2)
    (hp : 0 ≤ K) (m : 0 ≤ M) (v : 0 ≤ V) (f : FlatGrid n)
    (e : ∀ y, ‖f y‖ ≤ K*(n:ℝ)⁻¹^2*(1+siteRadius y)*w y) :
    ‖divideRadial n f‖ ≤ K*(9*R*M + R⁻¹*V) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow]
  refine (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _)
    (divide_bound y f hp (a y) (e y)) 2).trans ?_
  simp_rw [mul_assoc K, mul_pow K, ←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (shell_estimate p w a b l).trans ?_
  linarith only [show 0 ≤ R^2*M^2 by positivity,show 0 ≤ R*M*R⁻¹*V by positivity]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.inside_shell
#print axioms XuGap.MagneticGrid.shell_estimate
#print axioms XuGap.MagneticGrid.radial_l2
