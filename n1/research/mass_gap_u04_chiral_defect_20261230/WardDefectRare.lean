import XuGap.WardDefectMoments
import XuGap.WardDefectTail
import XuGap.WardGramEndpoint

/-!
# Keep the sharp quadratic tail constant with only 8p degrees
-/

noncomputable section
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

theorem rare (hp : 0 < p) {h b : ℝ} (hh : 0 ≤ h) (hb : 0 < b) (hle : h/b ≤ 1/4)
    (s : Finset I) (hs : ∀ i ∈ s, singular A i ≤ h) (hn : 4 ≤ s.card) :
    (s.card:ℝ)^2 * pressure A p 0 ≤ 16 * (h/b)^2 * reference A p (8*p) b := by
  have hx := div_nonneg hh hb.le
  by_cases hu : 8*p ≤ s.card
  · apply (scaled A p (8*p) 2 hp (by omega) (by omega) hh hb s hs hu).trans
    exact mul_le_mul_of_nonneg_right (tail_constant (8*p) (by omega) hx hle)
      (reference_nn _ _ _ _)
  · have he : (1:ℝ)^(4*p) ≤ (s.card.choose s.card:ℝ) := by simp
    have hw := extract A p (8*p) hp (le_of_not_ge hu) hh hb s hs he
    rw [one_mul] at hw
    apply (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tail_constant s.card hn hx hle) (reference_nn _ _ _ _)

theorem rare_signed (hp : 0 < p) {h b : ℝ} (hh : 0 ≤ h) (hb : 0 < b) (hle : h/b ≤ 1/4)
    (s : Finset I) (hs : ∀ i ∈ s, singular A i ≤ h) (j : ℤ) (hj : j.natAbs ≤ s.card) :
    chargedSquare j * pressure A p 0 ≤ 16 * (h/b)^2 * reference A p (8*p) b := by
  by_cases hn : 4 ≤ j.natAbs
  · rw [charged_high j hn,← sq_abs,← Int.cast_abs,← Int.natCast_natAbs]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj) _) (pressure_nonneg _ _ _)).trans
        (rare A p hp hh hb hle s hs (hn.trans hj))
  · rw [charged_low j (by omega),zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (reference_nn _ _ _ _)

#print axioms XuGap.WardDefect.rare
#print axioms XuGap.WardDefect.rare_signed

end XuGap.WardDefect
