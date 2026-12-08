import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite algebra for Chebyshev range compression and spectral cutoff.
No infinite-series bound, probability law or gauge-field limit is formalized. -/
open scoped BigOperators
namespace D06.Round78

theorem cheb_step (x Tprev Tcur Tnext : ℝ) (h : Tnext+Tprev=2*x*Tcur) :
    ((1+x)/2)*Tcur = (Tprev+2*Tcur+Tnext)/4 := by
  linarith

theorem binomial_total (j : ℕ) :
    ∑ k ∈ Finset.range (2*j+1), (2*j).choose k = 4^j := by
  rw [Nat.sum_range_choose, pow_mul]
  rfl

/-- The folded upper/lower Pascal row, with central coefficient counted once. -/
theorem folded_binomial_total (j : ℕ) :
    (2*j).choose j + 2*(∑ k ∈ Finset.range j, (2*j).choose (j+1+k))=4^j := by
  have hsym : (∑ k ∈ Finset.range j, (2*j).choose (2*j-k)) =
      ∑ k ∈ Finset.range j, (2*j).choose k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact Nat.choose_symm (by omega)
  have href : (∑ k ∈ Finset.range j, (2*j).choose (j+1+k)) =
      ∑ k ∈ Finset.range j, (2*j).choose (2*j-k) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    congr 1
    omega
  have hsum : (∑ k ∈ Finset.range (2*j+1), (2*j).choose k) =
      (∑ k ∈ Finset.range j, (2*j).choose k) +
        (2*j).choose j + ∑ k ∈ Finset.range j, (2*j).choose (j+1+k) := by
    rw [show 2*j+1=(j+1)+j by omega, Finset.sum_range_add, Finset.sum_range_succ]
  rw [href,hsym]
  have ht := binomial_total j
  rw [hsum,href,hsym] at ht
  omega

/-- Finite Markov bound for a nonnegative weighted tail. -/
theorem weighted_tail {ι : Type*} (s : Finset ι) (w k : ι → ℝ) (R : ℝ)
    (hR : 0<R) (hw : ∀ i ∈ s, 0≤w i)
    (hk : ∀ i ∈ s, R^2≤(k i)^2) :
    ∑ i ∈ s, w i ≤ (∑ i ∈ s, w i*(k i)^2)/R^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hR)).2
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hk i hi) (hw i hi))

theorem spectral_split {ι : Type*} (s : Finset ι) (E a : ι → ℝ) :
    (∑ i ∈ s, E i) =
      (∑ i ∈ s, a i*E i)+(∑ i ∈ s, (1-a i)*E i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem spectral_domination {ι : Type*} (s : Finset ι) (E a : ι → ℝ)
    (hE : ∀ i ∈ s, 0≤E i) (ha0 : ∀ i ∈ s, 0≤a i) (ha1 : ∀ i ∈ s, a i≤1) :
    0≤(∑ i ∈ s, (1-a i)*E i) ∧ (∑ i ∈ s, (1-a i)*E i)≤∑ i ∈ s, E i := by
  constructor
  · exact Finset.sum_nonneg (fun i hi => mul_nonneg (sub_nonneg.mpr (ha1 i hi)) (hE i hi))
  · apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_right (show 1-a i≤1 by linarith [ha0 i hi]) (hE i hi)
    simpa only [one_mul] using h

theorem split_low_high {ι : Type*} (s : Finset ι) (E a : ι → ℝ) (δ : ℝ)
    (hE : ∀ i ∈ s, 0≤E i) (ha1 : ∀ i ∈ s, 1-a i≤δ) :
    ∑ i ∈ s, (1-a i)*E i ≤ δ*(∑ i ∈ s, E i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (ha1 i hi) (hE i hi))

/-- Conditional orthogonality on a finite fibre with normalized weights.
No positivity premise is needed for this identity. -/
theorem centered_orthogonal {ι : Type*} (s : Finset ι) (p f : ι → ℝ) (μ : ℝ)
    (hp : ∑ i ∈ s, p i=1) (hμ : ∑ i ∈ s, p i*f i=μ) :
    ∑ i ∈ s, p i*(f i-μ)=0 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp, hμ, one_mul, sub_self]

theorem projector_energy {ι : Type*} (s : Finset ι) (p f : ι → ℝ) (μ : ℝ)
    (hp : ∑ i ∈ s, p i=1) (hμ : ∑ i ∈ s, p i*f i=μ) :
    ∑ i ∈ s, p i*f i*(f i-μ) = ∑ i ∈ s, p i*(f i-μ)^2 := by
  have h := centered_orthogonal s p f μ hp hμ
  have hsum : (∑ i ∈ s, p i*f i*(f i-μ)) =
      (∑ i ∈ s, p i*(f i-μ)^2)+(∑ i ∈ s, μ*(p i*(f i-μ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, ← Finset.mul_sum, h, mul_zero, add_zero]

#print axioms cheb_step
#print axioms binomial_total
#print axioms folded_binomial_total
#print axioms weighted_tail
#print axioms spectral_split
#print axioms spectral_domination
#print axioms split_low_high
#print axioms centered_orthogonal
#print axioms projector_energy
end D06.Round78
