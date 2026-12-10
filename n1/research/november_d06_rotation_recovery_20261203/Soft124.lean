import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace D06R124Soft

-- The cylinder strip: transported vertical side variables cancel on a closed orbit.
theorem strip_stokes {ι G : Type*} [Fintype ι] [CommGroup G]
    (step : ι ≃ ι) (lower upper side : ι → G) :
    (∏ i, lower i * side (step i) * (upper i)⁻¹ * (side i)⁻¹)
      = (∏ i, lower i) * (∏ i, upper i)⁻¹ := by
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, step.prod_comp side]
  simp [mul_assoc]

-- Ordered uniform endpoint-pair count on the transverse torus.
theorem opposite_endpoint_count (nminus nplus : ℕ) :
    (nminus+nplus)^2-(nminus^2+nplus^2)=2*nminus*nplus := by
  have h : (nminus+nplus)^2 = 2*nminus*nplus + (nminus^2+nplus^2) := by ring
  rw [h, Nat.add_sub_cancel]

-- A transverse balanced field has at least this disagreement density.
theorem balanced_disagree (f : ℝ) (hl : 1/4 ≤ f) (hr : f ≤ 3/4) :
    3/8 ≤ 2*f*(1-f) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem nearUnanimous_or_cost (f : ℝ) (hl : 1/16 ≤ f) (hr : f ≤ 15/16) :
    30/256 ≤ 2*f*(1-f) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

-- Four endpoint minorities can spoil <=1/4 positions, then one marginal must be rough.
theorem robust_cylinder_cost (tot large weakA weakB : ℝ)
    (h : (3/4)*tot ≤ large+weakA+weakB) (hl : large ≤ tot/2) :
    tot/8 ≤ weakA ∨ tot/8 ≤ weakB := by
  by_contra! hn
  obtain ⟨ha,hb⟩ := hn
  linarith

-- Any local one-step majority switch starts balanced (tie convention immaterial).
theorem switch_near_left (a b : ℝ) (h : a ≤ 1/2) (h' : 1/2 ≤ b)
    (hd : b-a ≤ 1/8) : 1/4 ≤ a ∧ a ≤ 3/4 := by constructor <;> linarith
theorem switch_near_right (a b : ℝ) (h : b ≤ 1/2) (h' : 1/2 ≤ a)
    (hd : a-b ≤ 1/8) : 1/4 ≤ a ∧ a ≤ 3/4 := by constructor <;> linarith

-- Finite spectral tail: no positivity assumption on K apart from nonnegative I-K.
theorem spectral_tail {ι : Type*} [Fintype ι] (energy mass : ι → ℝ) (cut : ℝ)
    (hm : ∀ i, 0 ≤ mass i) (he : ∀ i, 0 ≤ energy i) :
    cut * (∑ i, if cut < energy i then mass i else 0)
      ≤ ∑ i, energy i*mass i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    by_cases h : cut < energy i
    · simp [h]
      exact mul_le_mul_of_nonneg_right h.le (hm i)
    · simp only [h, ↓reduceIte, mul_zero]
      exact mul_nonneg (he i) (hm i)

-- Variational pairing and orthogonal projection of the true per-bin mass increment.
theorem source_pair_bound (s d u e : ℝ)
    (h : d^2 ≤ s*d+e) (h1 : s^2 ≤ u) : d^2 ≤ u+2*e := by
  nlinarith [sq_nonneg (s-d)]

-- Exact signed normalized square-score variation without dividing by a rare fibre.
theorem blend_variance (p a b : ℝ) :
    (p*a+(1-p)*b)^2-p*a^2=(1-p)*b^2-p*(1-p)*(a-b)^2 := by ring

-- Core moment-price exponent: N^(3k)/N^k * N^(-4k) = N^(-2k).
theorem factorial_price (N : ℝ) (hN : N ≠ 0) (k : ℕ) :
    N^(3*k) / (N^k * N^(4*k)) * N^(2*k) = 1 := by
  rw [div_mul_eq_mul_div, ← pow_add, ← pow_add]
  have h : 3*k+2*k = k+4*k := by omega
  rw [h, div_self (pow_ne_zero _ hN)]

#print axioms strip_stokes
#print axioms opposite_endpoint_count
#print axioms balanced_disagree
#print axioms nearUnanimous_or_cost
#print axioms robust_cylinder_cost
#print axioms switch_near_left
#print axioms switch_near_right
#print axioms spectral_tail
#print axioms source_pair_bound
#print axioms blend_variance
#print axioms factorial_price

end D06R124Soft
