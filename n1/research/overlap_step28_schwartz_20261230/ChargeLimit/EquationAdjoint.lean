import ChargeLimit.EquationSegment
import ChargeLimit.EquationSlope

/-! The sign of the incoming adjoint derivative and the signed spin factor. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

lemma arc_neg (a : Fin 3) (t : ℝ) : arc a (-t) = (arc a t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← arc_add,neg_add_cancel,arc_zero]

def adjVelocity (r : Bool) (a : Fin 3) (g : SU2) : Matrix (Fin 3) (Fin 3) ℂ :=
  if r then -(adjoint g * ad (I • pauli a)) else ad (I • pauli a) * adjoint g

lemma adjVelocity_cont (r : Bool) (a : Fin 3) : Continuous (adjVelocity r a) := by
  cases r
  · exact continuous_const.mul adjoint_continuous
  exact (adjoint_continuous.mul continuous_const).neg

lemma adjVelocity_deriv (r : Bool) (e : Edge N) (a : Fin 3) (V : GaugeField N) :
    HasDerivAt (fun t => adjoint (turn r e a t V e)) (adjVelocity r a (V e)) 0 := by
  cases r
  · simp only [turn,mirror,Bool.false_eq_true,↓reduceIte,turnLink,Function.update_self]
    exact matrix_deriv fun b c => adjoint_arc a _ b c
  have h : HasDerivAt (fun t => adjoint (arc a t)) (ad (I • pauli a)) (-(0:ℝ)) := by
    rw [neg_zero]
    exact matrix_deriv fun b c => adjoint_deriv (arc_zero a)
      (fun i j => by simpa using arc_deriv a i j) b c
  have d := h.scomp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  simp only [Function.comp_def,arc_neg,neg_smul,one_smul] at d
  simp only [right,Function.update_self,adjoint_mul,adjVelocity,↓reduceIte,← mul_neg]
  exact d.const_mul _

/-- Positive right turn on an incoming link. -/
def positive (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField N) :=
  Function.update U e (U e * arc a t)

theorem right_slope {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {f : GaugeField N → V} (hf : Smooth f) (e : Edge N) (a : Fin 3) (U : GaugeField N) :
    Slope (fun t => f (positive e a t U)) (Clover.ori true • diff true e a f U) := by
  intro φ
  have h := diff_slope hf true e a U φ
  have h' := (show HasDerivAt _ _ (-(0:ℝ)) from by rw [neg_zero]; exact h).scomp
    (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  simpa only [Function.comp_def,right,arc_neg,inv_inv,neg_smul,one_smul,
    map_neg,Clover.ori,↓reduceIte,positive] using h'

end ChargeLimit.Equation
