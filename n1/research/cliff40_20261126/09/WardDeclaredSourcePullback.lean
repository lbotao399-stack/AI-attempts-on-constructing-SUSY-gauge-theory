import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace WardDeclaredSourcePullback

/-- Sixteen genuinely shared curvature tags have only eight
possible degree-two inverse factors, irrespective support count. -/
theorem shared_degree_cutoff (m : ℕ) : m < 2*(m/2+1) := by omega

/-- Literal physical g from an unnormalized row, not a radius change. -/
theorem induced_gate (β g ρ c E : ℝ) (hβ : 0<β) (hE : 0≤E)
    (hg : g^2=4/β) (h : 8*c*(E+1)*ρ^2≤β) :
    c*(g*ρ)^2 ≤ 1/(2*(E+1)) := by
  have hp : 0<2*(E+1) := by linarith
  apply (le_div_iff₀ hp).2
  calc
    c*(g*ρ)^2*(2*(E+1)) = (8*c*(E+1)*ρ^2)/β := by
      rw [mul_pow,hg]
      ring
    _ ≤ 1 := (div_le_one hβ).2 h

/-- A rowwise source pullback invoice pays each coefficient without
multiplying by the number of source degrees. -/
theorem weighted_row {ι : Type*} (S : Finset ι)
    (a ρ : ι → ℝ) (g R : ℝ)
    (hg : 0≤g) (hR : ∑ i ∈ S, |a i| * ρ i≤R) :
    ∑ i ∈ S, |g*a i| * ρ i≤g*R := by
  simp only [abs_mul,abs_of_nonneg hg,mul_assoc,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hR hg

/-- Products of two physically unnormalized row prices retain g². -/
theorem fluctuation_scaling (g a b : ℝ) :
    (g*a)*(g*b)=g^2*(a*b) := by ring

#print axioms shared_degree_cutoff
#print axioms induced_gate
#print axioms weighted_row
#print axioms fluctuation_scaling
end WardDeclaredSourcePullback
