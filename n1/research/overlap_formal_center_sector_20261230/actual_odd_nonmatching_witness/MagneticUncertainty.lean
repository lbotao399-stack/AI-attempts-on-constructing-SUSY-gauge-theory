import MatchingGap

/-! On each active edge the uncertainty inequality needs only its Weyl
relation. There is no tensor product assumption about different edges. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem uncertainty_gram (W : WilsonFrame I) (θ : ℝ) (hp : 0 < θ)
    (hu : θ ≤ 16/1000) (i j : Axis)
    (h : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
    thetaTan θ • ((1-W.lap i)*(1-W.lap j) + (1-W.lap j)*(1-W.lap i)) ≤
      (2:ℝ) • lapPair W i j := by
  let X := W.diff i + Complex.I • W.diff j
  have mix := (theta_spin_rules θ hp hu W i j h).2.2
  have q := congrArg (fun Z : Op I => Complex.I • Z) mix
  dsimp only at q
  rw [ithetaZ_smul] at q
  have e : formGram X =
      (2:ℝ) • lapPair W i j - diagSq W i j -
      Complex.I • (W.diff i * W.diff j - W.diff j * W.diff i) := by
    simp only [formGram,X,star_add,star_smul,W.diff_skew,Complex.star_def,Complex.conj_I,
      neg_smul,smul_neg,neg_neg,add_mul,mul_add,neg_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Complex.I_mul_I,lapPair,diagSq]
    rw [smul_sub]
    have ii := W.lap_diff_sq i
    have jj := W.lap_diff_sq j
    linear_combination (norm := module) ii + jj
  have p : 0 ≤ diagSq W i j := by
    have z (k : Axis) := formGram_nonneg (W.lap k)
    simp only [formGram,(W.lap_sa _).star_eq] at z
    exact add_nonneg (z i) (z j)
  rw [← q]
  apply sub_nonneg.mp
  refine (add_nonneg (formGram_nonneg X) p).trans_eq ?_
  rw [e]
  abel

theorem single_plane_floor (W : WilsonFrame I) (θ : ℝ) (hp : 0 < θ)
    (hu : θ ≤ 16/1000) (i j : Axis)
    (h : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
    (49/100*θ) • (1:Op I) ≤ lapPair W i j := by
  have hs : θ ≤ 16/1000 := by linarith
  obtain ⟨u,v⟩ := thetaA_bounds θ hp hs
  have a := thetaB_bound θ hp hs
  unfold thetaB at a
  unfold thetaA at u v a
  have pos : 0 ≤ thetaTan θ := by linarith
  have c : 199/100 ≤ 1 + Real.cos θ := by nlinarith [sq_nonneg (thetaTan θ)]
  have d : 0 ≤ 1/100 - thetaTan θ := by linarith
  let L := lapPair W i j
  have p : 0 ≤ L := add_nonneg (W.lap_nonneg i) (W.lap_nonneg j)
  have r : (199/100:ℝ) • (1:Op I) - (2:ℝ) • L ≤
      (1-W.lap i)*(1-W.lap j) + (1-W.lap j)*(1-W.lap i) := by
    apply sub_nonneg.mp
    refine (add_nonneg (smul_nonneg (β:=Op I) (sub_nonneg.mpr c) zero_le_one)
      (sub_nonneg.mpr (theta_anticom_lower θ W i j h))).trans_eq ?_
    simp only [L,lapPair,sub_mul,mul_sub,mul_one,one_mul]
    module
  have b := (smul_le_smul_of_nonneg_left r pos).trans (uncertainty_gram W θ hp hs i j h)
  have z : 0 ≤ 199/100*thetaTan θ - (202/100)*(49/100*θ) := by linarith
  have t : 0 ≤ (202/100:ℝ) • (L - (49/100*θ) • (1:Op I)) := by
    refine (add_nonneg (add_nonneg (sub_nonneg.mpr b) (smul_nonneg (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 2) d) p)) (smul_nonneg z zero_le_one)).trans_eq ?_
    unfold L
    module
  have g := smul_nonneg (by norm_num : (0:ℝ) ≤ 100/202) t
  rw [smul_smul,show (100/202:ℝ)*(202/100)=1 by norm_num,one_smul] at g
  exact sub_nonneg.mp g

theorem disjoint_floor (W : WilsonFrame I) (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (h : W.T 0 * W.T 1 = thetaQ θ • (W.T 1 * W.T 0))
    (k : W.T 2 * W.T 3 = thetaQ θ • (W.T 3 * W.T 2)) :
    (98/100*θ) • (1:Op I) ≤ scalarLap W := by
  rw [scalarLap,← scalarLap_formula,Fin.sum_univ_four]
  refine le_trans (le_of_eq ?_) ((add_le_add (single_plane_floor W θ hp hu 0 1 h)
    (single_plane_floor W θ hp hu 2 3 k)).trans_eq ?_)
  · module
  · unfold lapPair
    abel

#print axioms uncertainty_gram
#print axioms single_plane_floor
#print axioms disjoint_floor
end Actual1655.EvenFlux
