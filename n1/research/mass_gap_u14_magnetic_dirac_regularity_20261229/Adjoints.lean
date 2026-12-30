import Regularity.TrialMaps

/-!
# The three elementary formal adjoints with compact support
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset


theorem times_symmetric {f : Vec → ℝ} (p : ContDiff ℝ ∞ f) (u v : Trial) :
    form (timesOp f p u) v = form u (timesOp f p v) := by
  apply integral_congr_ae
  filter_upwards with x
  exact (real_inner_smul_left (u.val x) (v.val x) (f x)).trans
    (real_inner_smul_right (u.val x) (v.val x) (f x)).symm

theorem coord_symmetric (a : Vec) (i : Fin 4) (u v : Trial) :
    form (xOp a i u) v = form u (xOp a i v) :=
  times_symmetric _ _ _

theorem real_symmetric (i : Fin 4) (u v : Fiber) :
    ⟪G i u,v⟫_ℝ = ⟪u,G i v⟫_ℝ := by
  rw [real_inner_eq_re_inner (𝕜:=ℂ),real_inner_eq_re_inner (𝕜:=ℂ),symmetric]

theorem spin_symmetric (i : Fin 4) (u v : Trial) :
    form (spinOp i u) v = form u (spinOp i v) := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x => real_symmetric i (u.val x) (v.val x)

theorem grad_skew (i : Fin 4) (u v : Trial) :
    form u (gradOp i v) = -form (gradOp i u) v := by
  let B : Fiber →L[ℝ] Fiber →L[ℝ] ℝ := innerSL ℝ
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (v:=e i) (B:=B) (f:=u.val) (g:=v.val) (integrable_inner (gradOp i u) v)
    (integrable_inner u (gradOp i v)) (integrable_inner u v) u.diff v.diff

#print axioms XuGap.MagneticGrid.Regularity.times_symmetric
#print axioms XuGap.MagneticGrid.Regularity.coord_symmetric
#print axioms XuGap.MagneticGrid.Regularity.real_symmetric
#print axioms XuGap.MagneticGrid.Regularity.spin_symmetric
#print axioms XuGap.MagneticGrid.Regularity.grad_skew

end XuGap.MagneticGrid.Regularity
