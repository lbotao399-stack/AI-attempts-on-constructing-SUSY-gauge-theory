import Paper.GaugeEnergy
import Paper.Transport
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- Literal directed link used by `transport`. -/
def pathStep (U : GaugeField N) (x : Lattice N) (s : Step) : SU2 :=
  if s.2 then U (x,s.1) else (U (x-unitStep s.1,s.1))⁻¹

/-- Derivative of the actual directed link in the ambient complex matrix algebra. -/
def pathStepDifferential (U : GaugeField N) (A : LinkField N) (x : Lattice N) (s : Step) : Two :=
  if s.2 then (I • linkMatrix A (x,s.1)) * (U (x,s.1)).val
  else ((U (x-unitStep s.1,s.1))⁻¹ : SU2).val * (I • (-linkMatrix A (x-unitStep s.1,s.1)))

lemma bend_at_zero (A : LinkField N) (U : GaugeField N) : bend A 0 U = U := by
  funext e
  apply Subtype.ext
  change (expSU fun a => 0*A (e.1,e.2,a)).val*(U e).val=(U e).val
  rw [expSU_flow,flow_zero,one_mul]

lemma step_differential_literal (U : GaugeField N) (A : LinkField N) (x : Lattice N) (s : Step) :
    HasDerivAt (fun t => (pathStep (bend A t U) x s).val) (pathStepDifferential U A x s) 0 := by
  obtain ⟨i,d⟩ := s
  cases d
  · let e : Lattice N × Fin 4 := (x-unitStep i,i)
    have heq (t : ℝ) : (pathStep (bend A t U) x (i,false)).val = ((U e)⁻¹ : SU2).val * flow (-linkMatrix A e) t := by
      simp only [pathStep,Bool.false_eq_true,if_false,bend]
      rw [_root_.mul_inv_rev]
      change ((U e)⁻¹ : SU2).val * ((expSU fun a => t*A (e.1,e.2,a))⁻¹ : SU2).val = _
      rw [expSU_inv]; rfl
    have h := (flow_deriv (-linkMatrix A e) 0).const_mul ((U e)⁻¹ : SU2).val
    rw [flow_zero,mul_one] at h
    simpa only [heq,pathStepDifferential,Prod.snd,Bool.false_eq_true,if_false,Prod.fst,e] using h
  · let e : Lattice N × Fin 4 := (x,i)
    have heq (t : ℝ) : (pathStep (bend A t U) x (i,true)).val = flow (linkMatrix A e) t * (U e).val := by
      simp only [pathStep,if_true,bend]
      change (expSU fun a => t*A (e.1,e.2,a)).val*(U e).val = _
      rw [expSU_flow]; rfl
    have h := (flow_deriv (linkMatrix A e) 0).mul_const (U e).val
    rw [flow_zero,mul_one] at h
    simpa only [heq,pathStepDifferential,Prod.snd,if_true,Prod.fst,e] using h

/-- Exact linear derivative of the whole actual directed path. Includes all return tails. -/
def pathDifferential (U : GaugeField N) (A : LinkField N) (x : Lattice N) : List Step → Two
  | [] => 0
  | s::w => pathStepDifferential U A x s * (transport U (move x s) w).val +
      (pathStep U x s).val * pathDifferential U A (move x s) w

lemma transport_bend_derivative (U : GaugeField N) (A : LinkField N) (w : List Step) : ∀ x : Lattice N,
    HasDerivAt (fun t => (transport (bend A t U) x w).val) (pathDifferential U A x w) 0 := by
  induction w with
  | nil => intro x; simpa [transport,pathDifferential] using (hasDerivAt_const (0:ℝ) (1:Two))
  | cons s w ih =>
    intro x
    have h := (step_differential_literal U A x s).fun_mul (ih (move x s))
    rw [bend_at_zero] at h
    change HasDerivAt (fun t => (pathStep (bend A t U) x s).val * (transport (bend A t U) (move x s) w).val) _ 0
    exact h

/-- The derivative of the literal sum whose quaternionic polar defines blockGauge. -/
theorem crossing_sum_derivative {N : ℕ+} (U : GaugeField (N*3*2)) (A : LinkField (N*3*2))
    (y : Lattice (N*2)) (i : Fin 4) :
    HasDerivAt (fun t => crossingSum (bend A t U) y i)
      (∑ d : Fin 4 → Fin 3, pathDifferential U A (centerSite y) (crossing i d)) 0 := by
  unfold crossingSum
  exact HasDerivAt.fun_sum (fun d _ => transport_bend_derivative U A (crossing i d) (centerSite y))
end
end Paper
#print axioms Paper.step_differential_literal
#print axioms Paper.transport_bend_derivative
#print axioms Paper.crossing_sum_derivative
