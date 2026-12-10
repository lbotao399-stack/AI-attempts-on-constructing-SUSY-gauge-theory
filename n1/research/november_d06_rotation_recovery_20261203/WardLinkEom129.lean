import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace D06R129WardLink
/-- Subtract the true endpoint-averaged force, leaving its ordinary backward difference. -/
theorem force_endpoint (here prev : ℝ) : -2*here-(-(here+prev)) = -(here-prev) := by ring

/-- The true two-end anticommutator has exactly the same test average on either off-diagonal block. -/
theorem action_endpoint (x y j : ℝ) : (x*j+j*y)/4 = ((x+y)/2)*(j/2) := by ring

/-- div(TA)=div(T* A)=0, new Haar flux is minus the clover divergence. -/
theorem haar_tangent (a f L : ℝ) (hf : f=a/2) (hl : L=(-2*a)/4) : L = -f := by linarith

/-- The endpoint average of a transverse trace difference commutes with the backward difference. -/
theorem haar_trace_difference (a b c d : ℝ) :
    ((3/8)*(a-b)+(3/8)*(c-d))/2 = (3/8)*((a+c)/2-(b+d)/2) := by ring

/-- Separate both action derivatives and add the Haar divergence back, not with the opposite sign. -/
theorem joint_action_score (g f yg yf divG divH cg frem : ℝ)
    (hg : g-yg=divG+cg) (hf : f-yf=frem) :
    g+f=(yg+yf-divH)+(divG+divH)+cg+frem := by linarith
end D06R129WardLink
#print axioms D06R129WardLink.force_endpoint
#print axioms D06R129WardLink.action_endpoint
#print axioms D06R129WardLink.haar_tangent
#print axioms D06R129WardLink.haar_trace_difference
#print axioms D06R129WardLink.joint_action_score
