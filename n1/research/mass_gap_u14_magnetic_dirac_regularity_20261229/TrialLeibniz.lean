import Regularity.TrialMaps

/-!
# Euler commutators on smooth compact tests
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


theorem coord_grad (a x : Vec) (i j : Fin 4) :
    fderiv ℝ (coordFn a j) x (e i) = if i=j then 1 else 0 := by
  have p := ((ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ).hasFDerivAt (x:=x)).sub_const (a j)
  change fderiv ℝ (fun y => (ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ) y - a j) x (e i) = _
  rw [p.fderiv]
  simp [e,Pi.single_apply,eq_comm]

theorem weighted_grad {f : Vec → ℝ} (p : ContDiff ℝ ∞ f) (i : Fin 4) (u : Trial) (x : Vec) :
    atPoint x (gradOp i (timesOp f p u)) =
      f x • atPoint x (gradOp i u) + fderiv ℝ f x (e i) • atPoint x u := by
  change fderiv ℝ (fun y => f y • u.val y) x (e i) = _
  rw [fderiv_smul ((contDiff_infty_iff_fderiv.mp p).1 x) (u.diff x)]
  rfl

theorem dx (a : Vec) (i j : Fin 4) :
    gradOp i * xOp a j = xOp a j * gradOp i + if i=j then 1 else 0 := by
  apply op_ext
  intro u x
  simp only [Module.End.mul_apply,LinearMap.add_apply,map_add,xOp,weighted_grad,times_eval,coord_grad]
  by_cases h : i = j <;> simp [h]

theorem second_gradient (i j : Fin 4) (u : Trial) (x : Vec) :
    atPoint x (gradOp i (gradOp j u)) = fderiv ℝ (fderiv ℝ u.val) x (e i) (e j) := by
  change fderiv ℝ (fun y => fderiv ℝ u.val y (e j)) x (e i) = _
  have c := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp u.smooth).2).1
  rw [fderiv_clm_apply (c x) (differentiableAt_const (e j))]
  simp

theorem grad_grad (i j : Fin 4) : Commute (gradOp i) (gradOp j) := by
  apply op_ext
  intro u x
  simp only [Module.End.mul_apply,second_gradient]
  have h : ContDiff ℝ 2 u.val := by simpa using contDiff_infty.mp u.smooth 2
  exact (h.contDiffAt.isSymmSndFDerivAt (x:=x) (by simp)) _ _

theorem times_times {f g : Vec → ℝ} (p : ContDiff ℝ ∞ f) (q : ContDiff ℝ ∞ g) :
    Commute (timesOp f p) (timesOp g q) := by
  apply op_ext
  intro u x
  exact smul_comm (f x) (g x) (u.val x)

#print axioms XuGap.MagneticGrid.Regularity.coord_grad
#print axioms XuGap.MagneticGrid.Regularity.weighted_grad
#print axioms XuGap.MagneticGrid.Regularity.dx
#print axioms XuGap.MagneticGrid.Regularity.second_gradient
#print axioms XuGap.MagneticGrid.Regularity.grad_grad
#print axioms XuGap.MagneticGrid.Regularity.times_times

end XuGap.MagneticGrid.Regularity
