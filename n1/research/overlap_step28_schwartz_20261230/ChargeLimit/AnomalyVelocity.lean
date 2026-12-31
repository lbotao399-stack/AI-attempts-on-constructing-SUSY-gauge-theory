import ChargeLimit.AnomalyRelative
import ChargeLimit.Rapidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The sign of the rapidity is fixed by Paper.hat. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Frames Wedge

def velocity (i : Fin 4) (u : X) : X := u i • e 3 + u 3 • e i

lemma boostField_eq (i : Fin 4) (f : Test) (u : X) :
    boostField i f u = fderiv ℝ f u (velocity i u) := by
  simp only [boostField,LinearMap.add_apply,add_apply,field_eq,velocity,map_add,map_smul]

def leg (u : X) (i j : Fin 4) (t : ℝ) : ℝ := Real.cosh t * u i + Real.sinh t * u j

lemma leg_derivative (u : X) (i j : Fin 4) (t : ℝ) :
    HasDerivAt (leg u i j) (leg u j i t) t := by
  unfold leg
  rw [add_comm]
  exact ((Real.hasDerivAt_cosh t).mul_const _).add ((Real.hasDerivAt_sinh t).mul_const _)

lemma trajectory (u : X) (t : ℝ) :
    L (boost (-t)) u =
      (u 0 • e 0 + u 1 • e 1) + leg u 3 2 t • e 3 + leg u 2 3 t • e 2 := by
  rw [boost_action]
  ext i
  fin_cases i <;> simp [realAction,e,leg]

lemma boost_velocity (u : X) (t : ℝ) :
    velocity 2 (L (boost (-t)) u) = leg u 2 3 t • e 3 + leg u 3 2 t • e 2 := by
  simp [velocity,boost_action,realAction,leg]

lemma boost_point (u : X) (t : ℝ) :
    HasDerivAt (fun s => L (boost (-s)) u) (velocity 2 (L (boost (-t)) u)) t := by
  rw [boost_velocity]
  simp_rw [trajectory]
  exact (((leg_derivative u 3 2 t).smul_const (e 3)).const_add _).add
    ((leg_derivative u 2 3 t).smul_const (e 2))

end ChargeLimit.Anomaly
