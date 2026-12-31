import LatticeCharacter.Labels

/-! The quarter action preserves every individual coefficient norm, with no mixing between words. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
namespace OrderedIndex

def weight (l : List Factor) : ℂ := (l.map factorPhase).prod

theorem weight_four (l : List Factor) : weight l ^ 4 = 1 := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    change (factorPhase i * weight l) ^ 4 = _
    rw [mul_pow, factorPhase_four, ih, mul_one]

theorem weight_abs (l : List Factor) : ‖weight l‖ = 1 := by
  have e : ‖weight l‖ ^ 4 = 1 ^ 4 := by rw [← norm_pow, weight_four, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (4:ℕ) ≠ 0)).mp e

theorem coeff_quarter (l : List Factor) (P : Raw) :
    coeffL l (rawQuarter P) = weight l * coeffL l P := by
  induction mem_word P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    rw [rawQuarter_word, map_smul, smul_eq_mul]
    change weight w * coeff l (word w) = weight l * coeff l (word w)
    by_cases h : w = l
    · rw [h]
    · rw [coeff_word, if_neg h, mul_zero, mul_zero]
  | zero => simp only [map_zero, mul_zero]
  | add P Q _ _ a b => rw [map_add, map_add, a, b, map_add, mul_add]
  | smul c P _ a => rw [map_smul, map_smul, map_smul, a, smul_eq_mul, smul_eq_mul]; ring

theorem norm_coeff_quarter (l : List Factor) (P : Raw) :
    ‖coeff l (rawQuarter P)‖ = ‖coeff l P‖ := by
  change ‖coeffL l (rawQuarter P)‖ = ‖coeffL l P‖
  rw [coeff_quarter, norm_mul, weight_abs, one_mul]

end OrderedIndex

#print axioms OrderedIndex.weight_four
#print axioms OrderedIndex.weight_abs
#print axioms OrderedIndex.coeff_quarter
#print axioms OrderedIndex.norm_coeff_quarter
