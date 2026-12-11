import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace D06Hodge141

/-- Grid-corner interpolation cancels the linear part of a directional Taylor expansion. -/
theorem linearInterpolation (u v θ : ℝ) :
    (1-θ)*(u-((1-θ)*u+θ*v))+θ*(v-((1-θ)*u+θ*v)) = 0 := by ring

/-- Optimizing the global quadratic lower bound for a diagonal current form. -/
theorem formDiscriminant (h j c : ℝ) (hc : 0 < c)
    (hQ : ∀ z : ℝ, 0 ≤ h+j*z+c*z^2) : j^2 ≤ 4*c*h := by
  have hmin := hQ (-(j/(2*c)))
  have hc' : (0:ℝ) ≤ 4*c := by linarith
  have hh := mul_nonneg hc' hmin
  have he : (4*c)*(h+j*(-(j/(2*c)))+c*(-(j/(2*c)))^2)=4*c*h-j^2 := by
    field_simp [ne_of_gt hc]
    ring
  rw [he] at hh
  linarith

/-- The exact balanced remainder after complex polarization and Cauchy. -/
theorem balanceRemainder (x y p q u : ℝ) (hu : u ≠ 0) :
    (x^2/u+u*y^2)*(p^2/u+u*q^2)-(x*q+y*p)^2=(x*p/u-u*y*q)^2 := by
  field_simp [hu]
  ring

/-- On the longer clock this is the unique one-vertex roster not eliminated. -/
theorem lastSingleRoster (l b j : ℕ) (hl : 0 < l) (hb : 0 < b)
    (hj : 2 ≤ j) (hs : l+b+j=4) : l=1 ∧ b=1 ∧ j=2 := by omega

/-- Exact one-insertion price on the every-mass mesoscopic clock. -/
theorem singlePrice (a r β R L D : ℝ) (hβ : β ≠ 0) (hR : R ≠ 0) (hL : L ≠ 0) :
    a^2*β*R^4*D*(r^2/(β*R^2*L))^2 = (a^2*r^4)*D/(β*L^2) := by
  field_simp [hβ,hR,hL]

/-- Square of the one-bare-mass-leg price, not an assumed gap. -/
theorem massLegPriceSq (a r β R L D M : ℝ) (hβ : β ≠ 0) (hR : R ≠ 0) (hL : L ≠ 0) :
    a^4*β^2*R^8*D*M*(r^2/(β*R^2*L))^3 =
      (a^2*r^3)^2*R^2*D*M/(β*L^3) := by
  field_simp [hβ,hR,hL]

/-- Completing the square for the auxiliary linear pencil used only to price
the ordered double-first-current coefficient. -/
theorem pencilSquare (x b : ℝ) : -(b^2/4) ≤ x^2-b*x := by
  nlinarith [sq_nonneg (x-b/2)]

#print axioms pencilSquare
#print axioms linearInterpolation
#print axioms formDiscriminant
#print axioms balanceRemainder
#print axioms lastSingleRoster
#print axioms singlePrice
#print axioms massLegPriceSq
end D06Hodge141
