import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace D06MovingSchur147

/-- Exact two-sided expansion without smallness of the high insertion. -/
theorem resolventTwo {R : Type*} [Ring R] (F S J : R)
    (hl : F = S-S*J*F) (hr : F = S-F*J*S) :
    F = S-S*J*S+S*J*F*J*S := by
  calc
    F = S-S*J*F := hl
    _ = S-S*J*(S-F*J*S) := by conv_lhs => rhs; rhs; rw [hr]
    _ = _ := by noncomm_ring

/-- Variation of a static dressed source from a varying high inverse:
the three Leibniz terms cannot be merged when factors do not commute. -/
theorem dressedLinear {R : Type*} [Ring R]
    (b c v db dc dv du : R) :
    du-(db*c*v+b*dc*v+b*c*dv) =
      du-db*c*v-b*dc*v-b*c*dv := by noncomm_ring

/-- All signs in the ordered high-retardation factor pairing. -/
theorem retardedProduct {R : Type*} [Ring R] (l r a b c k u v : R) :
    -(l*c-u*k*a*c)*(c*r-c*b*k*v) =
    -(l*c*c*r)+l*c*c*b*k*v+u*k*a*c*c*r-u*k*a*c*c*b*k*v := by
  noncomm_ring

/-- A hypercubic quartic remains after tracing out an ordinary neutral
high representation, with no coupling to the artificial penalty. -/
theorem tracelessSquare {R : Type*} [CommRing R] (a b c d : R) :
    (4*a-(a+b+c+d))^2+(4*b-(a+b+c+d))^2+
    (4*c-(a+b+c+d))^2+(4*d-(a+b+c+d))^2 =
     16*(a^2+b^2+c^2+d^2)-4*(a+b+c+d)^2 := by ring

theorem axisDiagPrice : (16:ℚ)-4-(4-4) = 12 := by norm_num

/-- Eliminate the block using only a two-sided inverse, no commutation. -/
theorem staticHigh {R : Type*} [Ring R] (h c b x v : R) (hc : h*c=1) :
    h*(c*v-c*b*x)+b*x=v := by
  calc
    _ = (h*c)*v-(h*c)*b*x+b*x := by noncomm_ring
    _ = v := by rw [hc]; simp

theorem gramCompletion {R : Type*} [Ring R] (w W p P L G : R) (gl : G*L=1) (gr : L*G=1) :
    (W+P*L)*G*(w+L*p)=W*G*w+W*p+P*w+P*L*p := by
  calc
    _ = W*G*w+W*(G*L)*p+P*(L*G)*w+P*L*(G*L)*p := by noncomm_ring
    _ = _ := by rw [gl,gr]; simp

#print axioms gramCompletion
#print axioms resolventTwo
#print axioms dressedLinear
#print axioms retardedProduct
#print axioms tracelessSquare
#print axioms axisDiagPrice
#print axioms staticHigh
end D06MovingSchur147
