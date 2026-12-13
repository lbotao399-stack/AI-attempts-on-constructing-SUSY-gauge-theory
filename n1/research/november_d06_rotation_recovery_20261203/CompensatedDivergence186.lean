import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/- Algebra for the compensated cube and physical Wick factor.
   No path integral, Gaussian limit or continuum theorem is formalized. -/
namespace D06CompensatedDivergence186
section
variable {R : Type*} [Ring R]
def J (a b : R) := a*b-b*a
def K (a b c d e f : R) :=
  2*(J a b+J a c+J b c-J d e-J d f-J e f)

theorem complete_reversal (a b c d e f : R) :
    K (-c) (-b) (-a) (-f) (-e) (-d) = -K a b c d e f := by
  simp only [K,J]
  noncomm_ring

theorem six_order_collapsed (a b c d e f : R) :
    2*K a b c d e f + K e f (-c) (-d) a b + K (-a) d e b c (-f) =
      -2*J (a-c+d-f) (d+e+f-a-b-c) := by
  simp only [K,J]
  noncomm_ring

theorem good_transport_pullback (a b c : R) :
    J ((1+a)*b) c = J b c + J (a*b) c := by
  simp only [J]
  noncomm_ring
end

theorem orthonormal_inner_bracket_contraction (z1 z2 z3 t1 t2 t3 : ℚ) :
    (z2*t2+z3*t3)+(z1*t1+z3*t3)+(z1*t1+z2*t2) =
      2*(z1*t1+z2*t2+z3*t3) := by ring

theorem adjoint_trace_unit_norm (a x y z : ℚ) (h : a^2+x^2+y^2+z^2=1) :
    4*a^2-1=3-4*(x^2+y^2+z^2) := by linarith

theorem actual_projection_range {n k l : Type*} [Fintype n] [Fintype k]
    (P : Matrix n n ℚ) (D : Matrix n k ℚ) (V : Matrix k l ℚ)
    (h : P*D=D) : P*(D*V)=D*V := by rw [←Matrix.mul_assoc,h]

theorem actual_witness_scale :
    (8*3*8*16*6 : ℚ)*(-2/3) = -12288 := by norm_num

#print axioms complete_reversal
#print axioms six_order_collapsed
#print axioms good_transport_pullback
#print axioms orthonormal_inner_bracket_contraction
#print axioms adjoint_trace_unit_norm
#print axioms actual_projection_range
#print axioms actual_witness_scale
end D06CompensatedDivergence186
