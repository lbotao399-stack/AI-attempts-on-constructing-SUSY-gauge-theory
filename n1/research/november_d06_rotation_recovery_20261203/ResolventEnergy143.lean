import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace D06ResolventEnergy143
open scoped BigOperators

/-- Actual finite weighted projection Pythagoras when d is variational
orthogonal projection of f. The analytic function spaces are separate. -/
theorem projection_energy {ι : Type*} (I : Finset ι) (w f d : ι → ℝ)
    (ho : ∑ i ∈ I, w i*f i*d i = ∑ i ∈ I, w i*(d i)^2) :
    (∑ i ∈ I, w i*(f i-d i)^2) =
      (∑ i ∈ I, w i*(f i)^2) - ∑ i ∈ I, w i*(d i)^2 := by
  have hs : ∀ i : ι, w i * (f i - d i)^2 =
      w i * (f i)^2 + (-2)*(w i*f i*d i) + w i*(d i)^2 := by
    intro i
    ring
  simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ho]
  ring

/-- Splitting actual compact energy into discarded complement and common good form. -/
theorem removed_energy (r full good bad d source : ℝ)
    (hs : full = (1-r)*good + bad)
    (hd : d = source) :
    full-(1-r)*source=bad+(1-r)*(good-d) := by
  rw [hs, hd]
  ring

/-- Two scalar energy projection errors add in a norm-square budget. -/
theorem paired_error (x y z : ℝ) :
    (x-z)^2 ≤ 2*(x-y)^2+2*(y-z)^2 := by
  nlinarith [sq_nonneg ((x-y)-(y-z))]

/-- p=8 complex diffusion form, exact sector angle tan²=9/7. -/
theorem p8_accretive (x y : ℝ) :
    7*(6*x*y)^2 ≤ 9*(7*x^2+y^2)^2 := by
  nlinarith [sq_nonneg (7*x^2-y^2)]

/-- Caccioppoli cross term absorption. -/
theorem collar_young (a b : ℝ) : 2*|a*b| ≤ a^2/2+2*b^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a|-2*|b|), sq_abs a, sq_abs b]

/-- Four-dimensional actual six-face full-stiffness rarity at K=1. -/
theorem rarity_price (N : ℝ) (hN : 0 < N) :
    N^4/N^24=1/N^20 := by field_simp

/-- Fixed-volume real strong squared normalized source price at λ=N⁻¹⁸. -/
theorem fixed_real_price (N : ℝ) (hN : 0 < N) :
    N^2*N^18/N^20=1 := by field_simp

theorem joint_real_price (N : ℝ) (hN : 0 < N) :
    N*N^19/N^20=1 := by field_simp

/-- At p=8, r^(1/2−1/8)=r^(3/8); robust exact power guard. -/
theorem p8_price (N : ℝ) (hN : 0 < N) :
    (1/N^20)^3=(1/N^15)^4 := by field_simp

/-- Fixed-P bare endpoint cross price N^-15/2 a^-4, using N=b². -/
theorem shear_cross_price (b : ℝ) (hb : 0 < b) :
    b^8/b^15=1/b^7 := by field_simp

/-- Squared virtual endpoint error N^-15 a^-6. -/
theorem shear_square_price (N : ℝ) (hN : 0 < N) :
    N^6/N^15=1/N^9 := by field_simp

#print axioms projection_energy
#print axioms removed_energy
#print axioms paired_error
#print axioms p8_accretive
#print axioms collar_young
#print axioms rarity_price
#print axioms fixed_real_price
#print axioms joint_real_price
#print axioms p8_price
#print axioms shear_cross_price
#print axioms shear_square_price
end D06ResolventEnergy143
