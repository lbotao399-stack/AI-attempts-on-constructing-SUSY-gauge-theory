import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06CutRenyi150

/-- Keeping the original Wilson onsite term gives the missing-hop penalty. -/
theorem edgeAttenuation (t a b c : ℝ) :
    t*(a+b-2*c) + (1-t)*(a+b) = a+b-2*t*c := by ring

theorem edgeAttenuationNonnegative (t a b c : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 2*c ≤ a+b) :
    0 ≤ a+b-2*t*c := by
  rw [← edgeAttenuation]
  exact add_nonneg (mul_nonneg ht (by linarith))
    (mul_nonneg (by linarith) (add_nonneg ha hb))

/-- Two conditional likelihoods in the same deterministic envelope. -/
theorem quotientEnvelope (a b C : ℝ) (hC : 0 < C)
    (ha : a ≤ C) (hb : 1/C ≤ b) : a/b ≤ C^2 := by
  have hb' : 0 < b := lt_of_lt_of_le (one_div_pos.mpr hC) hb
  apply (div_le_iff₀ hb').mpr
  have hmul : C^2 * (1/C) ≤ C^2*b :=
    mul_le_mul_of_nonneg_left hb (sq_nonneg C)
  have heq : C^2*(1/C) = C := by field_simp
  linarith

/-- Exact cancellation of a positive separator marginal against its base measure. -/
theorem marginalReciprocal {ι : Type*} (s : Finset ι) (p h : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) :
    ∑ i ∈ s, p i * (h i / p i) = ∑ i ∈ s, h i := by
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [(ne_of_gt (hp i hi))]

/-- Pointwise density-ratio cap under actual joint probability. -/
theorem renyiJointCap {ι : Type*} (s : Finset ι) (joint r k : ι → ℝ) (C : ℝ)
    (hj : ∀ i ∈ s, 0 ≤ joint i) (hr : ∀ i ∈ s, r i ≤ C*k i)
    (hk : ∑ i ∈ s, joint i * k i = 1) :
    ∑ i ∈ s, joint i * r i ≤ C := by
  calc
    ∑ i ∈ s, joint i * r i ≤ ∑ i ∈ s, joint i * (C*k i) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hr i hi) (hj i hi))
    _ = C * ∑ i ∈ s, joint i * k i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = C := by rw [hk, mul_one]

/-- Algebraic minimizer of the actual small-profile entropy directional cap. -/
theorem directionalOptimizer (B S τ : ℝ) (hτ : 0 < τ)
    (hS : S = B*τ^2) :
    B*τ + S/τ = 2*B*τ := by
  rw [hS]
  field_simp
  ring


/-- Exact mixed coefficient by symmetric polarization. -/
theorem mixedPolarization (A B C l : ℝ) :
    (A + 2*l*B + l^2*C) - (A - 2*l*B + l^2*C) = 4*l*B := by ring

theorem balancedTangent (h l n : ℝ) (heq : n*l^2 = h^2) :
    h^2 + l^2*n = 2*h^2 := by
  nlinarith

#print axioms mixedPolarization
#print axioms balancedTangent
#print axioms edgeAttenuation
#print axioms edgeAttenuationNonnegative
#print axioms quotientEnvelope
#print axioms marginalReciprocal
#print axioms renyiJointCap
#print axioms directionalOptimizer
end D06CutRenyi150
