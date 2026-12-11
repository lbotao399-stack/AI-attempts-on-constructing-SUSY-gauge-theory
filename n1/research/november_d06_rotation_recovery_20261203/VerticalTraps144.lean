import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

namespace D06VerticalTraps144

/-- Lagrange identity for actual three-dimensional imaginary quaternion coordinates. -/
theorem crossGram (a b c x y z : ℝ) :
    (a^2+b^2+c^2)*(x^2+y^2+z^2) - (a*x+b*y+c*z)^2
    = (b*z-c*y)^2+(c*x-a*z)^2+(a*y-b*x)^2 := by ring

/-- Imaginary-vector adjoint displacement: q v qbar - v =
2[a b×v+b(b·v)-|b|² v] when q has unit length. -/
theorem adjointDisplacement (a b c d x y z : ℝ)
    (hu : a^2+b^2+c^2+d^2=1) :
    (a*(c*z-d*y)+b*(b*x+c*y+d*z)-(b^2+c^2+d^2)*x)^2 +
    (a*(d*x-b*z)+c*(b*x+c*y+d*z)-(b^2+c^2+d^2)*y)^2 +
    (a*(b*y-c*x)+d*(b*x+c*y+d*z)-(b^2+c^2+d^2)*z)^2 =
    (c*z-d*y)^2+(d*x-b*z)^2+(b*y-c*x)^2 := by
  calc
    _ = (a^2+b^2+c^2+d^2)*((c*z-d*y)^2+(d*x-b*z)^2+(b*y-c*x)^2) := by ring
    _ = _ := by rw [hu,one_mul]

/-- For an ordered pair of nonnegative Gram eigenvalues the smaller is at least det/trace. -/
theorem smallEig (a b : ℝ) (hs : 0<a+b) :
    a*b/(a+b) ≤ a := by
  apply (div_le_iff₀ hs).2
  nlinarith [sq_nonneg a]

/-- Two loop Gram lower bound when |b2|² ≤ C |b1|² and the second vector has
perpendicular component at least s. A,B,S are squared lengths. -/
theorem twoPin (A B S C : ℝ) (hA : 0<A) (hB : 0≤B) (hS : 0≤S) (hC : 0≤C)
    (hc : B ≤ C*A) : S/(1+C) ≤ A*S/(A+B) := by
  have h : 0<1+C := by linarith
  have h' : 0<A+B := by linarith
  apply (div_le_div_iff₀ h h').2
  nlinarith [mul_nonneg hS (sub_nonneg.mpr hc)]

/-- Exactly one (left or right) sign of each tangent cap can be chosen uphill
unless both are tangent to the same level set. -/
theorem chooseSlope (v : ℝ) : 0≤v ∨ 0≤-v := by rcases le_total 0 v with h|h; exact Or.inl h; exact Or.inr (neg_nonneg.mpr h)

/-- Repeated geometric density comparison only along two favorable moves. -/
theorem sequentialDensity (a b c K : ℝ) (hK : 0 ≤ K)
    (h1 : K*a ≤ b) (h2 : K*b ≤ c) : K^2*a ≤ c := by
  nlinarith [mul_le_mul_of_nonneg_left h1 hK]

/-- No commutation through the resolvent in the exceptional-set pairing. -/
theorem badEndpoint {R : Type*} [Ring R] (u J Q χ w : R)
    (hq : χ*Q=Q) (hj : J*χ=χ*J) : u*J*Q*w=u*χ*J*Q*w := by
  calc u*J*Q*w = u*J*(χ*Q)*w := by rw [hq]
       _ = u*(J*χ)*Q*w := by noncomm_ring
       _ = _ := by rw [hj]; noncomm_ring

theorem physicalPrices (η : ℚ) :
    -(81/32:ℚ)-3*η+1/2 = -65/32-3*η ∧ -(1:ℚ)-3*η+1/2 = -1/2-3*η := by constructor <;> ring

#print axioms crossGram
#print axioms adjointDisplacement
#print axioms smallEig
#print axioms twoPin
#print axioms chooseSlope
#print axioms sequentialDensity
#print axioms badEndpoint
#print axioms physicalPrices

end D06VerticalTraps144
