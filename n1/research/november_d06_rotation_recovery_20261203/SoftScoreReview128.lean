import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06R128SoftScoreReview

/-- A contribution on a zero-score atom was removed by the score-square tilt. -/
theorem zeroAtomDefect {e d r z : ℝ} (he : 0 < e)
    (hz : 0 ≤ z) (h : e * d = e * r + z) :
    d = r + z/e ∧ r ≤ d := by
  constructor
  · apply mul_right_cancel₀ he.ne'
    rw [add_mul, div_mul_cancel₀ _ he.ne']; nlinarith
  · nlinarith

/-- Reconstruction of normalized loss after mass mixing. Aggregating the bare
ratios, rather than their score-energy weighted contributions, is not justified. -/
theorem weightedMix {ι : Type*} (S : Finset ι) (w e d : ι → ℝ)
    :
    (∑ i ∈ S, w i * (e i * d i)) / (∑ i ∈ S, w i * e i) =
      ∑ i ∈ S, (w i * e i / (∑ k ∈ S, w k * e k)) * d i := by
  simp_rw [div_mul_eq_mul_div, ← mul_assoc]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- For two separated angular classes at least one entire class has conditional
expected directional loss no smaller than h (the supplied geometric lemma). -/
theorem pairCharge {a b u v h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hgeom : h ≤ u ∨ h ≤ v) :
    h * min a b ≤ a*u+b*v := by
  rcases hgeom with hu' | hv'
  · calc h * min a b ≤ u * min a b :=
          mul_le_mul_of_nonneg_right hu' (le_min ha hb)
         _ ≤ u*a := mul_le_mul_of_nonneg_left (min_le_left _ _) hu
         _ ≤ a*u+b*v := by nlinarith [mul_nonneg hb hv]
  · calc h * min a b ≤ v * min a b :=
          mul_le_mul_of_nonneg_right hv' (le_min ha hb)
         _ ≤ v*b := mul_le_mul_of_nonneg_left (min_le_right _ _) hv
         _ ≤ a*u+b*v := by nlinarith [mul_nonneg ha hu]

/-- Double counting is exact for any permutation; no order-two hypothesis is
needed. This handles odd cyclic character orders with floor(m/2). -/
theorem permutationCharge {ι : Type*} [Fintype ι] (τ : ι ≃ ι)
    (a u : ι → ℝ) (h : ℝ) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, 0 ≤ u i)
    (hh : ∀ i, h ≤ u i ∨ h ≤ u (τ i)) :
    h * (∑ i, min (a i) (a (τ i))) ≤ 2 * ∑ i, a i * u i := by
  have hx := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pairCharge (ha i) (ha (τ i)) (hu i) (hu (τ i)) (hh i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hx
  have hperm := τ.sum_comp (fun i => a i * u i)
  linarith

#print axioms zeroAtomDefect
#print axioms weightedMix
#print axioms pairCharge
#print axioms permutationCharge
end D06R128SoftScoreReview
