import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! R113 finite clock-factor envelopes and weighted contact clearing.
The exact trigonometric factorization and analytic transfer/collar suppliers
are proved separately in the proof note, not asserted as Lean axioms here. -/
open scoped BigOperators
namespace D06R113Neutral

theorem finite_gap_product {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, (1 + f i)) ≤ Real.exp (∑ i ∈ s, f i) := by
  calc
    (∏ i ∈ s, (1 + f i)) ≤ ∏ i ∈ s, Real.exp (f i) :=
      Finset.prod_le_prod₀ (fun i hi => by linarith [h i hi])
        (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (f i))
    _ = Real.exp (∑ i ∈ s, f i) := by rw [Real.exp_sum]

theorem uniform_band_lower (power denominator M : ℝ)
    (hp : 0 ≤ power) (hd : 0 < denominator) (hM : denominator ≤ Real.exp M) :
    power / Real.exp M ≤ power / denominator :=
  div_le_div_of_nonneg_left hp hd hM

theorem clock_factor_envelope {ι : Type*} (s : Finset ι) (x coeff Q D : ℝ)
    (root : ι → ℝ)
    (hf : ∀ i ∈ s, |x - root i| ≤ D) :
    |coeff * Q * ∏ i ∈ s, (x - root i)| ≤
      |coeff| * |Q| * D^s.card := by
  have hprod : |∏ i ∈ s, (x-root i)| ≤ D^s.card := by
    rw [Finset.abs_prod]
    calc
      (∏ i ∈ s, |x-root i|) ≤ ∏ _i ∈ s, D :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hf
      _ = D^s.card := by simp
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem projective_weighted_difference {ι : Type*} (s : Finset ι)
    (K C : ι → ℝ) (eps M : ℝ)
    (he : 0 ≤ eps)
    (hK : ∀ i ∈ s, |K i| ≤ eps)
    (hC : ∀ i ∈ s, |C i| ≤ M) :
    |∑ i ∈ s, K i * C i| ≤ (s.card : ℝ) * (eps * M) := by
  calc
    |∑ i ∈ s, K i*C i| ≤ ∑ i ∈ s, |K i*C i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, eps*M := Finset.sum_le_sum (fun i hi => by
      rw [abs_mul]
      exact mul_le_mul (hK i hi) (hC i hi) (abs_nonneg _) he)
    _ = (s.card : ℝ)*(eps*M) := by simp

theorem sum_contact_clearing {ι : Type*} (s : Finset ι)
    (c H : ι → ℝ) (e : ℝ) (hz : ∑ i ∈ s, c i = 0) :
    (∑ i ∈ s, c i * (e+H i)) = (∑ i ∈ s, c i*H i) := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hz, zero_mul, zero_add]

theorem force_cross_restore (m t d t2 d2 : ℝ) :
    m * (d - t) * (d2 - t2) = m * (d*d2) - m * (d*t2) -
      m * (t*d2) + m * (t*t2) := by ring

#print axioms finite_gap_product
#print axioms uniform_band_lower
#print axioms clock_factor_envelope
#print axioms projective_weighted_difference
#print axioms sum_contact_clearing
#print axioms force_cross_restore
end D06R113Neutral
