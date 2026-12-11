import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-! Finite algebra and rational exponent guards only; no continuum or Wilson analytic formalization. -/
namespace D06GlobalMidpoint149

def prim (delta x : ℚ) : ℚ := delta * (x^3/3 + delta*x^2/2)

theorem midpoint_primitive (delta a c : ℚ) :
    (prim delta (a+c/2) - prim delta (a-c/2))/4 - delta*c^3/48
      = delta*c*a*(a+delta)/4 := by
  unfold prim
  ring

theorem reflected_end (delta e f : ℚ) :
    (prim delta (e-delta) - prim delta f)/4 =
      delta^4/24 - delta^2*(e^2+f^2)/8 + delta*(e^3-f^3)/12 := by
  unfold prim
  ring

/-- Telescoping in the first nontrivial time-ordered simplex coefficient.
The ring may be noncommutative. -/
theorem triangle_boundary2 {R : Type*} [Ring R] (H P : R) :
    H*(P*H-H*P) + (P*H-H*P)*H = P*H^2-H^2*P := by
  noncomm_ring

theorem triangle_boundary3 {R : Type*} [Ring R] (H P : R) :
    H^2*(P*H-H*P) + H*(P*H-H*P)*H + (P*H-H*P)*H^2
      = P*H^3-H^3*P := by
  noncomm_ring

/-- Test normalization: the fast moment cancels only the near slow read. -/
theorem reassemble (u chi full slow : ℚ) :
    u*slow + u*chi*(full-slow) =
      u*chi*full + u*(1-chi)*slow := by ring

theorem orbit_normalization : (4:ℚ)*6/24=1 := by norm_num

theorem broad_mixed_exponents (eta : ℚ) :
    (2:ℚ)-2/3-4/3=0 ∧
    (-3:ℚ)-5/32-42/32+4+15/32-3*eta = -3*eta := by constructor <;> ring

theorem broad_cubic_exponents (eta : ℚ) :
    (2:ℚ)-4/3-2/3=0 ∧
    (-6:ℚ)-5/16-21/32+6+15/16-3*eta = -1/32-3*eta := by constructor <;> ring

theorem old_split_clock_exponents (eta : ℚ) :
    (6*(5/6-eta)-5 = -6*eta) ∧
    (8*(5/8-eta)-5 = -8*eta) ∧
    (6-2*(5/6-eta)=13/3+2*eta) ∧
    (6-2*(5/8-eta)=19/4+2*eta) := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem new_split_clock_exponents (eta : ℚ) :
    (6*(2/3-eta)-4 = -6*eta) ∧
    (8*(1/2-eta)-4 = -8*eta) ∧
    (5-2*(2/3-eta)=11/3+2*eta) ∧
    (5-2*(1/2-eta)=4+2*eta) := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem refined_core_gain : (15/64:ℚ)-1/12=29/192 := by norm_num

#print axioms midpoint_primitive
#print axioms reflected_end
#print axioms triangle_boundary2
#print axioms triangle_boundary3
#print axioms reassemble
#print axioms orbit_normalization
#print axioms broad_mixed_exponents
#print axioms broad_cubic_exponents
#print axioms old_split_clock_exponents
#print axioms new_split_clock_exponents
#print axioms refined_core_gain
end D06GlobalMidpoint149
