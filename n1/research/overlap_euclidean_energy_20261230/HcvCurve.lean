import HcvCut
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog

/-!
# Holomorphic curves of continuous functions on the compact spectrum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection HeatPower EuclideanEnergy Complex
namespace HeatCurve
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

def logPart (r : C(X,ℂ)) {δ : ℝ} (d : 0 < δ) : C(X,ℂ) :=
  ⟨fun x => -I * ↑(Real.log (max ‖r x‖ δ)),
    by
      have h : Continuous (fun x => Real.log (max ‖r x‖ δ)) :=
        (r.continuous.norm.max continuous_const).log
          (fun x => ne_of_gt (d.trans_le (le_max_right _ _)))
      have g : Continuous (fun x => (↑(Real.log (max ‖r x‖ δ)) : ℂ)) :=
        Complex.continuous_ofReal.comp h
      exact (show Continuous (fun _ : X => -I) from continuous_const).mul g⟩

def approx (r : C(X,ℂ)) {δ : ℝ} (d : 0 < δ) (w : ℂ) : C(X,ℂ) :=
  r * NormedSpace.exp ℂ (w • logPart r d)

theorem approx_apply (r : C(X,ℂ)) {δ : ℝ} (d : 0 < δ) (w : ℂ) (x : X) :
    approx r d w x = cut δ w (r x) := by
  rw [approx,NormedSpace.exp_continuousMap_eq,cut,Complex.exp_eq_exp_ℂ]
  simp [logPart]

theorem smooth (r : C(X,ℂ)) {δ : ℝ} (d : 0 < δ) :
    Differentiable ℂ (approx r d) := by
  intro w
  exact differentiableAt_const _ |>.mul (hasDerivAt_exp_smul_const (logPart r d) w).differentiableAt

theorem phase_cont (w : ℂ) : Continuous (phase w) :=
  (clock_continuous w.re).mul (power_cont _)

def curve (r : C(X,ℂ)) (w : ℂ) : C(X,ℂ) :=
  ⟨fun x => phase w (r x),(phase_cont w).comp r.continuous⟩

#print axioms HeatCurve.logPart
#print axioms HeatCurve.approx
#print axioms HeatCurve.approx_apply
#print axioms HeatCurve.smooth
#print axioms HeatCurve.phase_cont
#print axioms HeatCurve.curve
end HeatCurve
