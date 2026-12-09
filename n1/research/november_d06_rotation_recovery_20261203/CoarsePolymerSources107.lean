import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Real finite bookkeeping for the R107 annealed-polymer / auxiliary source norm.
The physical signed lift, normalized gauge disintegration and Berezin exterior
algebra are verified in the written proofs, not axiomatized here. -/
namespace D06.CoarsePolymerSources107
open scoped BigOperators

/-- Four-path guard and noise budget. -/
theorem localGuardBudget (δ : ℝ) (hδ : 0 < δ) :
    9*(δ/512) + 4*(36*(δ/512)+δ/8) < δ := by linarith

theorem conditionalNoiseExponent (β δ t : ℝ) (_hβ : 0 ≤ β)
    (ht : β/2 ≤ t) : β*δ^2/256 ≤ t*δ^2/128 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg δ)]

/-- Binomial occupancy MGF bound; moment inputs are inequalities for actual all-set events. -/
theorem occupancyMGF (p t : ℝ) (n : ℕ) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    (1+p*(Real.exp t-1))^n ≤ Real.exp ((n:ℝ)*p*(Real.exp t-1)) := by
  have he : 1 ≤ Real.exp t := by simpa using Real.exp_le_exp.mpr ht
  have hz : 0 ≤ p*(Real.exp t-1) := mul_nonneg hp (sub_nonneg.mpr he)
  have hb : 1+p*(Real.exp t-1) ≤ Real.exp (p*(Real.exp t-1)) := by
    linarith [Real.add_one_le_exp (p*(Real.exp t-1))]
  calc
    _ ≤ (Real.exp (p*(Real.exp t-1)))^n := pow_le_pow_left₀ (by linarith) hb n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Binomial expansion over ALL subsets bounds the restricted even-contact sum. -/
theorem evenContactBound (a b : ℝ) (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑ j ∈ (Finset.range (n+1)).filter (fun j=>j%2=0),
      (n.choose j : ℝ)*a^(n-j)*b^j) ≤ (a+b)^n := by
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*a^(n-j)*b^j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j hj hjnot
      positivity
    _ = (a+b)^n := by
      rw [add_comm a b, add_pow]
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- Sublevel sum of a scalar geometric kernel, expressed without division. -/
theorem finiteGeometricBound (r : ℝ) (n : ℕ) (hr : 0 ≤ r) (_hu : r ≤ 1) :
    (1-r) * (∑ j ∈ Finset.range n, r^j) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htel : (1-r) * (∑ j ∈ Finset.range n, r^j) = 1-r^n := by
      clear ih
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    rw [Finset.sum_range_succ, mul_add, htel]
    have h := pow_nonneg hr (n+1)
    rw [pow_succ] at h
    nlinarith

/-- The mean stack bound uses the actual squared scaling 1/3. -/
theorem actualMeanStack (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/3:ℝ)^j) ≤ 3/2 := by
  have h := finiteGeometricBound (1/3:ℝ) n (by norm_num) (by norm_num)
  linarith

/-- Rate choice for a large local allowance in the occupancy bound. -/
theorem occupancyLocalRate (t ρ M u : ℝ) (ht : 1 ≤ t) (hr : 0 ≤ ρ) (hM : 0 ≤ M) :
    -t*u-(t-1)*ρ*M ≤ -t*u := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) hr) hM
  linarith

#print axioms localGuardBudget
#print axioms conditionalNoiseExponent
#print axioms occupancyMGF
#print axioms evenContactBound
#print axioms finiteGeometricBound
#print axioms actualMeanStack
#print axioms occupancyLocalRate
end D06.CoarsePolymerSources107
