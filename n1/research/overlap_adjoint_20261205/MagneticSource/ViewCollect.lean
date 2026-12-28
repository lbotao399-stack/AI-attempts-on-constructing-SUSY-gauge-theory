import ViewSquare

/-!
# Uniform recovery of an original field from all its local readings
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

open XuGap.NativeFourierGradient947 (coordinateStep)

theorem grid_volume (n : ℕ) [NeZero n] : Fintype.card (FlatSite n) = n^4 := by
  simp [FlatSite,Fintype.card_fun]

theorem collect_views (hn : 8 ≤ n) (A : Config n) (u : Fields n)
    {r : ℝ} (p : 0 ≤ r) (h : ∀ x j, ‖localColor A x j u‖ ≤ r) :
    ‖u‖ ≤ 1024*r := by
  have e : (∑ y : FlatSite n, taper y^2) * ‖u‖^2 ≤ (n:ℝ)^4*(3*r^2) := by
    rw [← collected_energy A u]
    refine (sum_le_sum fun x _ => sum_le_sum fun j _ => pow_le_pow_left₀
      (norm_nonneg _) (h x j) 2).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,grid_volume,Nat.cast_pow]
    norm_num
  have b := mul_le_mul_of_nonneg_right (taper_mass hn) (sq_nonneg ‖u‖)
  rw [mul_assoc] at b
  have q : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have a : (n:ℝ)^4*‖u‖^2 ≤ (n:ℝ)^4*(1024*r)^2 := by
    exact b.trans ((mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 262144)).trans
      (by nlinarith only [mul_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^4) (sq_nonneg r)]))
  exact le_of_sq_le_sq (le_of_mul_le_mul_left a (by positivity)) (by positivity)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.grid_volume
#print axioms XuGap.MagneticGrid.collect_views
