import LocalGradient

/-!
# A lower bound for the total squared cutoff in the overlapping radial charts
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

def subcube (n : ℕ) (t : Fin 4 → Fin (n/8)) : FlatSite n :=
  fun i => ((t i).val : ZMod n)

omit [NeZero n] in
theorem subcube_lift (t : Fin 4 → Fin (n/8)) (i : Fin 4) :
    liftFreq (subcube n t) i = ((t i).val : ℤ) :=
  ZMod.valMinAbs_natCast_of_le_half ((t i).isLt.le.trans (Nat.div_le_div_left (by decide) (by decide)))

theorem cube_inj (n : ℕ) : Function.Injective (subcube n) := by
  intro t u e
  funext i
  apply Fin.ext
  have a := congrArg (fun y => liftFreq y i) e
  simp only [subcube_lift] at a
  exact_mod_cast a

theorem cube_taper (t : Fin 4 → Fin (n/8)) :
    1/2 ≤ taper (subcube n t) := by
  have a : ActualNativeInverseSum.radius (liftFreq (subcube n t)) ≤ n/8 := by
    rw [ActualNativeInverseSum.radius,Finset.sup_le_iff]
    intro i _
    rw [subcube_lift,Int.natAbs_natCast]
    exact (t i).isLt.le
  have u : 8*siteRadius (subcube n t) ≤ n := by
    unfold siteRadius
    exact_mod_cast show 8*ActualNativeInverseSum.radius (liftFreq (subcube n t)) ≤ n by omega
  have p : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    (siteRadius_nonneg (subcube n t))) u 2
  apply le_trans _ (le_max_right _ _)
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [b,sq_nonneg (n:ℝ)]

theorem taper_mass (hn : 8 ≤ n) :
    (n:ℝ)^4 ≤ 262144 * ∑ y : FlatSite n, taper y ^ 2 := by
  let e : (Fin 4 → Fin (n/8)) ↪ FlatSite n := ⟨subcube n,cube_inj n⟩
  have h : (∑ _t : Fin 4 → Fin (n/8), (1/2:ℝ)^2) ≤ ∑ y : FlatSite n, taper y^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ.map e)) (fun _ _ _ => sq_nonneg _))
    rw [sum_map]
    exact sum_le_sum fun t _ => pow_le_pow_left₀ (by norm_num) (cube_taper t) _
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at h
  have a : (n:ℝ) ≤ 16*((n/8:ℕ):ℝ) := by
    exact_mod_cast show n ≤ 16*(n/8) by omega
  linarith only [h,pow_le_pow_left₀ (Nat.cast_nonneg n) a 4]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.subcube_lift
#print axioms XuGap.MagneticGrid.cube_inj
#print axioms XuGap.MagneticGrid.cube_taper
#print axioms XuGap.MagneticGrid.taper_mass
