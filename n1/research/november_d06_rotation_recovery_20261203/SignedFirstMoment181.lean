import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/- Finite R181 identities only. No Haar or signed transfer result is
   formalized; see the proof for the exact #528 analytic supplier. -/
namespace D06SignedFirstMoment181

theorem color_self_bracket (a b c x y z : ℚ) :
    a*(b*z-c*y)+b*(c*x-a*z)+c*(a*y-b*x)=0 := by ring

section
variable {R : Type*} [Ring R]
theorem differentiated_face_constant_split (C Q Qs : R) :
    C*Q+Qs*C-(C+C) = C*(Q-1)+(Qs-1)*C := by noncomm_ring

theorem rooted_loop_difference (A B : R) :
    A*B-1=(A-1)+A*(B-1) := by noncomm_ring

theorem triple_ordered_telescope (A B C : R) :
    A*B*C-1=(A-1)+A*(B-1)+A*B*(C-1) := by noncomm_ring
end

theorem adjoint_trace_force (t dq : ℚ) :
    -(2*t*dq)=8*(-dq/2)+4*(t-2)*(-dq/2) := by ring

theorem signed_centered_test (x y a b xy : ℚ) :
    (x-a)*(y-b)-(xy-a*b)=x*y-a*y-b*x-xy+2*a*b := by ring

theorem centered_contact_product (a b x y dx dy : ℚ) :
    dx*(y-b)+(x-a)*dy = dx*y+x*dy-b*dx-a*dy := by ring

theorem gaussian_odd_moment (x : ℚ) (h : x = -x) : x = 0 := by linarith

theorem gaussian_six_orders_factor :
    (1/2 : ℚ)*(2^3/3)*6*8=64 := by norm_num

theorem symmetric_quadratic_trace_order {n : Type*} [Fintype n]
    [DecidableEq n] (A B C : Matrix n n ℚ)
    (hA : Matrix.transpose A=A) (hB : Matrix.transpose B=B) (hC : Matrix.transpose C=C) :
    Matrix.trace ((A*B)*C) = Matrix.trace ((A*C)*B) := by
  calc
    _ = Matrix.trace (Matrix.transpose ((A*B)*C)) := (Matrix.trace_transpose _).symm
    _ = Matrix.trace (C*(B*A)) := by
      rw [Matrix.transpose_mul,Matrix.transpose_mul,hA,hB,hC]
    _ = Matrix.trace ((B*A)*C) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (B*(A*C)) := by rw [Matrix.mul_assoc]
    _ = _ := Matrix.trace_mul_comm _ _

#print axioms color_self_bracket
#print axioms differentiated_face_constant_split
#print axioms rooted_loop_difference
#print axioms triple_ordered_telescope
#print axioms adjoint_trace_force
#print axioms signed_centered_test
#print axioms centered_contact_product
#print axioms gaussian_odd_moment
#print axioms gaussian_six_orders_factor
#print axioms symmetric_quadratic_trace_order
end D06SignedFirstMoment181
