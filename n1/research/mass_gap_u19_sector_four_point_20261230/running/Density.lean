import SectorRunning.Angular

/-! Continuity at positive time separation and normalization of every polarization. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

def axisPoint (two : Bool) := timePoint (distance two)

theorem distance_pos (two : Bool) : 0 < distance two := by
  cases two <;> norm_num [distance]

theorem axis_norm (two : Bool) : ‖axisPoint two‖ = distance two := by
  rw [axisPoint,timePoint,EuclideanSpace.norm_single,Real.norm_of_nonneg (distance_pos two).le]

theorem axis_target (two : Bool) : model (axisPoint two) = target two := by
  rw [target_formula]
  ext p q : 1
  simp only [model,Matrix.of_apply,axis_norm,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  rw [axisPoint,angular_time _ _ (distance_pos two),div_eq_mul_inv,mul_comm]

theorem model_cont (two : Bool) (p q : Six) :
    ContinuousAt (fun u => model u p q) (axisPoint two) := by
  have hz : (‖axisPoint two‖:ℂ) ≠ 0 := by
    rw [axis_norm]
    exact ofReal_ne_zero.mpr (distance_pos two).ne'
  simp only [model, Matrix.of_apply,angular,axial]
  split_ifs <;> fun_prop (disch := exact pow_ne_zero _ hz)

def predicted (p q : Six) (i : Fin 4) (u : E4) : ℂ := quad (model u) p q i

theorem prediction (two : Bool) (p q : Six) (i : Fin 4) :
    predicted p q i (axisPoint two) = ↑(goal two p q i) := by
  rw [predicted,axis_target,quad_target]

theorem predicted_cont (two : Bool) (p q : Six) (i : Fin 4) :
    ContinuousAt (predicted p q i) (axisPoint two) :=
  (((model_cont two p p).add (continuousAt_const.mul (model_cont two p q))).add
    (continuousAt_const.mul (model_cont two q p))).add (model_cont two q q)

#print axioms SectorRunning.axisPoint
#print axioms SectorRunning.distance_pos
#print axioms SectorRunning.axis_norm
#print axioms SectorRunning.axis_target
#print axioms SectorRunning.model_cont
#print axioms SectorRunning.predicted
#print axioms SectorRunning.prediction
#print axioms SectorRunning.predicted_cont

end SectorRunning
end
