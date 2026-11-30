import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MaskedWardCollarResampling

/-- The full-law tower correction, with only the held-measurable gated
conditional-average identity supplied as an assumption. -/
theorem masked_tower (F gF q gQ gTF : ℝ) (h : gTF = gF) :
    q + (F - gF - q + gQ) + (gTF - gQ) = F := by
  rw [h]
  ring

theorem one_block_quotient (n a d : ℝ) (h : 1 + d ≠ 0) :
    (a+n)/(1+d) = a + (n-a*d)/(1+d) := by
  apply (div_eq_iff h).2
  rw [add_mul, div_mul_cancel₀ _ h]
  ring

/-- Positive actual probability resummation error from bounded scalar tail
numerator and a relative positive denominator. -/
theorem correction_bound (n a d R t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (ha : 0 ≤ R) (hn : |n| ≤ R*t) (h_a : |a| ≤ R)
    (hd : |d| ≤ t) :
    |(n-a*d)/(1+d)| ≤ 2*R*t/(1-t) := by
  have hden : 0 < 1+d := by
    have hdl := (abs_le.mp hd).1
    linarith
  have hden' : 0 < 1-t := by linarith
  have ha' : |a*d| ≤ R*t := by
    rw [abs_mul]
    exact mul_le_mul h_a hd (abs_nonneg _) ha
  have hnum : |n-a*d| ≤ 2*R*t := by
    calc
      |n-a*d| ≤ |n|+|a*d| := abs_sub _ _
      _ ≤ 2*R*t := by linarith
  rw [abs_div, abs_of_pos hden]
  have hd' : 1-t ≤ 1+d := by
    have hh := (abs_le.mp hd).1
    linarith
  calc
    |n-a*d|/(1+d) ≤ (2*R*t)/(1+d) := div_le_div_of_nonneg_right hnum hden.le
    _ ≤ (2*R*t)/(1-t) := by
      exact div_le_div_of_nonneg_left (by positivity) hden' hd'

/-- The two denominators are explicit; the reference never needs an absolute
partition lower bound. -/
theorem positive_relative_denominator (d t : ℝ) (hd : |d| ≤ t) (ht : t < 1) :
    0 < 1+d := by
  have h := (abs_le.mp hd).1
  linarith

/-- If a rooted mark appears exclusively in the tail, pointing one word
occurrence costs a first-order derivative rather than a volume factor.
This finite algebra encodes the product rule for the geometric denominator. -/
theorem pointed_quotient (t : ℝ) (h : 1-t ≠ 0) :
    2/(1-t)+2*t/(1-t)^2 = 2/(1-t)^2 := by
  field_simp
  ring

/-- Finite guard implication: when the full chart enforce holds and no
seed is present, both local coarse and held guards hold. -/
theorem bad_gate_seed (seed coarse held enforced : Prop)
    (hc : ¬seed → coarse) (hh : enforced → ¬seed → held)
    (he : enforced) (bad : ¬ (coarse ∧ held)) : seed := by
  by_contra ns
  exact bad ⟨hc ns, hh he ns⟩

#print axioms masked_tower
#print axioms one_block_quotient
#print axioms correction_bound
#print axioms positive_relative_denominator
#print axioms pointed_quotient
#print axioms bad_gate_seed
end MaskedWardCollarResampling
