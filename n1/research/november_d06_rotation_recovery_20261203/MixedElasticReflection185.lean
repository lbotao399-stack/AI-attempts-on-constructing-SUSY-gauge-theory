import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/- Finite algebra for R185. The AP interval/physical transfer and
   actual rooted chord decomposition are not axiomatized here. -/
namespace D06MixedElasticReflection185
section
variable {R : Type*} [Ring R]

def J (a b : R) := a*b-b*a
def K (a b c d e f : R) :=
  J a b + J a c + J b c - J d e - J d f - J e f

theorem first_order_swap (a b c d e f : R) :
    K (-a) d e b c (-f) + K a b c d e f =
      -J (a-f) (d+e+f-a-b-c) := by
  simp only [K,J]
  noncomm_ring

theorem second_order_swap (a b c d e f : R) :
    K e f (-c) (-d) a b + K a b c d e f =
      -J (d-c) (d+e+f-a-b-c) := by
  simp only [K,J]
  noncomm_ring

theorem compensated_split (Wbr Wc delta : R) :
    (Wbr+delta)+(Wc-delta) = Wbr+Wc := by noncomm_ring
end

theorem odd_mixed_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℚ) (hA : Matrix.transpose A = -A)
    (hB : Matrix.transpose B = B) : Matrix.trace (A*B) = 0 := by
  have h : Matrix.trace (A*B) = -Matrix.trace (A*B) := by
    calc
      _ = Matrix.trace (Matrix.transpose (A*B)) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (B*(-A)) := by rw [Matrix.transpose_mul,hA,hB]
      _ = -Matrix.trace (A*B) := by
        rw [Matrix.mul_neg,Matrix.trace_neg,Matrix.trace_mul_comm B A]
  linarith

theorem reverse_pair (l r c : ℚ) : c*l-c*r = -(c*r-c*l) := by ring

theorem even_detector (l r c w : ℚ) :
    w*(c*l-c*r)+w*(c*r-c*l)=0 := by ring

theorem raw_fixture_difference (a : ℚ) (h : a = (1536 : ℚ)/10000) :
    a ≠ 0 := by rw [h]; norm_num

#print axioms first_order_swap
#print axioms second_order_swap
#print axioms compensated_split
#print axioms odd_mixed_trace
#print axioms reverse_pair
#print axioms even_detector
#print axioms raw_fixture_difference
end D06MixedElasticReflection185
