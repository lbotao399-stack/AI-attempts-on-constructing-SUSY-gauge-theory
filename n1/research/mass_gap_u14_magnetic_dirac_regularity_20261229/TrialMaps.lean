import Regularity.Trial

/-!
# Differentiation, real multipliers and Clifford maps preserve the common smooth core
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


abbrev Operator := Module.End ℝ Trial

def gradOp (i : Fin 4) : Operator where
  toFun u := ⟨fun x => fderiv ℝ u.val x (e i),
    (contDiff_infty_iff_fderiv.mp u.smooth).2.clm_apply contDiff_const,
    u.support.fderiv_apply ℝ _⟩
  map_add' u v := by
    apply trial_ext
    intro x
    change fderiv ℝ (fun y => u.val y + v.val y) x (e i) =
      fderiv ℝ u.val x (e i) + fderiv ℝ v.val x (e i)
    rw [fderiv_add (u.diff x) (v.diff x)]
    rfl
  map_smul' r u := by
    apply trial_ext
    intro x
    change fderiv ℝ (fun y => r • u.val y) x (e i) = r • fderiv ℝ u.val x (e i)
    rw [fderiv_const_smul (u.diff x)]
    rfl

def gammaReal (i : Fin 4) : Fiber →L[ℝ] Fiber := (G i).toContinuousLinearMap.restrictScalars ℝ

def spinOp (i : Fin 4) : Operator where
  toFun u := ⟨gammaReal i ∘ u.val,(gammaReal i).contDiff.comp u.smooth,u.support.comp_left (map_zero (gammaReal i))⟩
  map_add' u v := trial_ext fun x => (gammaReal i).map_add (u.val x) (v.val x)
  map_smul' r u := trial_ext fun x => (gammaReal i).map_smul r (u.val x)

def timesOp (f : Vec → ℝ) (p : ContDiff ℝ ∞ f) : Operator where
  toFun u := ⟨f • u.val,p.smul u.smooth,u.support.smul_left⟩
  map_add' u v := trial_ext fun x => smul_add (f x) (u.val x) (v.val x)
  map_smul' r u := trial_ext fun x => smul_comm (f x) r (u.val x)

def coordFn (a : Vec) (i : Fin 4) (x : Vec) : ℝ := x i - a i

theorem coord_smooth (a : Vec) (i : Fin 4) : ContDiff ℝ ∞ (coordFn a i) :=
  ((ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).contDiff).sub contDiff_const

def xOp (a : Vec) (i : Fin 4) : Operator := timesOp (coordFn a i) (coord_smooth _ _)

theorem grad_eval (i : Fin 4) (u : Trial) (x : Vec) :
    atPoint x (gradOp i u) = fderiv ℝ u.val x (e i) := rfl

theorem spin_op_eval (i : Fin 4) (u : Trial) (x : Vec) :
    atPoint x (spinOp i u) = G i (atPoint x u) := rfl

theorem times_eval {f : Vec → ℝ} (p : ContDiff ℝ ∞ f) (u : Trial) (x : Vec) :
    atPoint x (timesOp f p u) = f x • atPoint x u := rfl

theorem x_eval (a : Vec) (i : Fin 4) (u : Trial) (x : Vec) :
    atPoint x (xOp a i u) = coordFn a i x • atPoint x u := rfl

theorem op_ext {T U : Operator}
    (h : ∀ (u : Trial) (x : Vec), atPoint x (T u) = atPoint x (U u)) : T = U :=
  LinearMap.ext (fun u => trial_ext (h u))

#print axioms XuGap.MagneticGrid.Regularity.Operator
#print axioms XuGap.MagneticGrid.Regularity.gradOp
#print axioms XuGap.MagneticGrid.Regularity.gammaReal
#print axioms XuGap.MagneticGrid.Regularity.spinOp
#print axioms XuGap.MagneticGrid.Regularity.timesOp
#print axioms XuGap.MagneticGrid.Regularity.coordFn
#print axioms XuGap.MagneticGrid.Regularity.coord_smooth
#print axioms XuGap.MagneticGrid.Regularity.xOp
#print axioms XuGap.MagneticGrid.Regularity.grad_eval
#print axioms XuGap.MagneticGrid.Regularity.spin_op_eval
#print axioms XuGap.MagneticGrid.Regularity.times_eval
#print axioms XuGap.MagneticGrid.Regularity.x_eval
#print axioms XuGap.MagneticGrid.Regularity.op_ext

end XuGap.MagneticGrid.Regularity
