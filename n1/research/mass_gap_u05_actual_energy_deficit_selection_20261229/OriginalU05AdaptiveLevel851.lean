import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
open Filter
namespace XuGap
theorem originalU05AdaptiveLevel851 (R W T : ℝ) (hR : 1 < R)
    (hW : 1 ≤ W) (hT : 0 ≤ T) (q0 : ℕ) :
    ∃ q : ℕ, q0 ≤ q ∧ T * W ≤ R ^ q ∧ R ^ q ≤ (R ^ q0 + R * T) * W := by
  classical
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hR).eventually_ge_atTop (T * W))
  have hex : ∃ q : ℕ, q0 ≤ q ∧ T * W ≤ R ^ q :=
    ⟨max q0 n, le_max_left .., hn _ (le_max_right ..)⟩
  let q := Nat.find hex
  obtain ⟨hq0,hq⟩ := Nat.find_spec hex
  have hpos : 0 ≤ R := by linarith
  refine ⟨q,hq0,hq,?_⟩
  by_cases h : q = q0
  · rw [h]
    have h₁ : R ^ q0 ≤ R ^ q0 * W := le_mul_of_one_le_right (pow_nonneg hpos _) hW
    have h₂ : R ^ q0 * W ≤ (R ^ q0 + R * T) * W := by
      gcongr
      linarith [mul_nonneg hpos hT]
    exact h₁.trans h₂
  · have hs : q0 ≤ q - 1 := by omega
    have hmin := Nat.find_min hex (show q - 1 < Nat.find hex by dsimp [q]; omega)
    have hh : R ^ (q-1) < T * W := lt_of_not_ge (fun hh => hmin ⟨hs,hh⟩)
    have he : q = q - 1 + 1 := by omega
    calc
      R^q = R^(q-1) * R := by conv_lhs => rw [he,pow_succ]
      _ ≤ (T*W)*R := mul_le_mul_of_nonneg_right hh.le hpos
      _ ≤ (R ^ q0 + R*T)*W := by
        rw [add_mul]
        have hnn : 0 ≤ R ^ q0 * W := mul_nonneg (pow_nonneg hpos _) (by linarith)
        nlinarith
#print axioms originalU05AdaptiveLevel851
end XuGap
