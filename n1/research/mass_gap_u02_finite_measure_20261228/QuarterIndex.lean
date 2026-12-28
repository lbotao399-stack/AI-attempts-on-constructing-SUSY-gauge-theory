import XuGap.AllMassSign

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# A single sign for the mass reflection and the quarter-angle Jacobian

The two transformations are different. The conclusion here compares their
determinants and identifies exactly the possible index obstruction.
-/

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
variable (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem index_mod_four :
    ∃ l : ℕ, indexValue r U = (modeCount r U:ℤ) - 4 * (l:ℤ) := by
  obtain ⟨l,e⟩ := minus_even r U ha
  refine ⟨l,?_⟩
  rw [indexValue,← count_chiral r U ha,e]
  omega

theorem quarter_index :
    Complex.exp (Complex.I * ((Real.pi / 2:ℝ):ℂ) * (indexValue r U:ℂ)) =
      Complex.I ^ modeCount r U := by
  obtain ⟨l,e⟩ := index_mod_four r U ha
  have t : Complex.I * ((Real.pi / 2:ℝ):ℂ) * (indexValue r U:ℂ) =
      (modeCount r U:ℂ) * ((Real.pi:ℂ) / 2 * Complex.I) -
        (l:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by
    rw [e]
    push_cast
    ring
  rw [t,Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I,
    Complex.exp_nat_mul_two_pi_mul_I,div_one]

theorem quarter_det :
    (rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det = Complex.I ^ modeCount r U := by
  rw [rotation_det r U ha,quarter_index r U ha]

theorem quarter_dichotomy :
    ((4:ℤ) ∣ indexValue r U ∧ Complex.I ^ modeCount r U = 1) ∨
    (¬ (4:ℤ) ∣ indexValue r U ∧ Complex.I ^ modeCount r U = -1) := by
  obtain ⟨l,e⟩ := index_mod_four r U ha
  obtain ⟨j,h⟩ := (physical_leading r U ha).2.2.1
  rw [e,h,← two_mul,pow_mul,Complex.I_sq]
  rcases Nat.even_or_odd j with ⟨a,ha'⟩|⟨a,ha'⟩
  · left
    exact ⟨by omega,(show Even j from ⟨a,ha'⟩).neg_one_pow⟩
  · right
    exact ⟨by omega,(show Odd j from ⟨a,ha'⟩).neg_one_pow⟩

theorem quarter_iff :
    ((rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det)⁻¹ = 1 ↔
      (4:ℤ) ∣ indexValue r U := by
  rw [quarter_det r U ha,inv_eq_one]
  rcases quarter_dichotomy r U ha with ⟨h,e⟩|⟨h,e⟩
  · exact iff_of_true e h
  · rw [e,iff_false_intro h]
    norm_num

#print axioms XuGap.OriginalMeasure.index_mod_four
#print axioms XuGap.OriginalMeasure.quarter_index
#print axioms XuGap.OriginalMeasure.quarter_det
#print axioms XuGap.OriginalMeasure.quarter_dichotomy
#print axioms XuGap.OriginalMeasure.quarter_iff

end XuGap.OriginalMeasure
