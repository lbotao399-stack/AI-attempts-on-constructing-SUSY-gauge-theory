import MixedGram
import KSpin

/-! Four active commutators for the six-edge field. -/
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

theorem comm_lower (W : WilsonFrame I) (θ : ℝ) (hp : 0 < θ)
    (hu : θ ≤ 16/1000) (i j : Axis)
    (h : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
    (995/1000*θ) • (1:Op I) - (2/100:ℝ) • lapPair W i j ≤
      skewCost (W.diff i) (W.diff j) := by
  obtain ⟨u,v⟩ := thetaA_bounds θ hp hu
  have a := thetaB_bound θ hp hu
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
  have w := (theta_spin_rules θ hp hu W i j h).2.2
  rw [skewCost,w,ithetaZ_smul]
  apply le_trans _ (smul_le_smul_of_nonneg_left r pos)
  apply sub_nonneg.mp
  refine (add_nonneg (smul_nonneg (by linarith : 0 ≤ 199/100*thetaTan θ - 995/1000*θ)
      (zero_le_one : (0:Op I) ≤ 1)) (smul_nonneg (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 2) d) p)).trans_eq ?_
  unfold L
  module

theorem diff_cost (W : WilsonFrame I) (i : Axis) :
    formGram (W.diff i) ≤ (2:ℝ) • W.lap i := by
  have e : formGram (W.diff i) + formGram (W.lap i) = (2:ℝ) • W.lap i := by
    rw [formGram,formGram,W.diff_skew,(W.lap_sa i).star_eq,neg_mul]
    linear_combination (norm := module) W.lap_diff_sq i
  exact (le_add_of_nonneg_right (formGram_nonneg _)).trans_eq e

theorem full_floor {N : Side} (hn : 20 ≤ N.val) (α : Axis → ℝ) :
    (137/100*fluxAngle N) • (1:Op (LineSite N)) ≤ scalarLap (firstLine N fullLabel α) := by
  let W := firstLine N fullLabel α
  have hp := angle_pos N
  have hu := angle_small hn
  obtain ⟨a,_,b,c,_,d⟩ := full_weyl N α
  have h := add_le_add (add_le_add (comm_lower W _ hp hu 0 1 a) (comm_lower W _ hp hu 0 3 b))
    (add_le_add (comm_lower W _ hp hu 1 2 c) (comm_lower W _ hp hu 2 3 d))
  have g := four_gram _ _ _ _ (W.diff_skew 0) (W.diff_skew 1) (W.diff_skew 2) (W.diff_skew 3)
  have r := add_le_add (add_le_add (diff_cost W 0) (diff_cost W 1))
    (add_le_add (diff_cost W 2) (diff_cost W 3))
  have p := ((smul_le_smul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 7/5)).trans g).trans
    (smul_le_smul_of_nonneg_left r (by norm_num))
  change _ ≤ scalarLap W
  rw [scalarLap,← scalarLap_formula,Fin.sum_univ_four]
  apply sub_nonneg.mp
  have extra := smul_nonneg (show 0 ≤ (5572/1000-4056/1000*137/100)*fluxAngle N by
    exact mul_nonneg (by norm_num) hp.le) (zero_le_one : (0:Op (LineSite N)) ≤ 1)
  refine (smul_nonneg (by norm_num : (0:ℝ) ≤ 1000/4056)
    (add_nonneg (sub_nonneg.mpr p) extra)).trans_eq ?_
  unfold lapPair
  module

#print axioms comm_lower
#print axioms diff_cost
#print axioms full_floor
end Actual1655.EvenFlux
