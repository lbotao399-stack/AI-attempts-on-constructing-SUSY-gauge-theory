import XuGap.WardDefectBinomial
import XuGap.WardDefectExtract

/-!
# All fixed moments of a true low singular-value count

The truncation degree depends on the moment order and the filter order.
It is independent of the total number of slots.
-/

noncomputable section
open scoped BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

theorem extracted_scale {n p q r : ℕ} (hq : 0 < q) (he : q = r * (4*p)) (hn : q ≤ n) :
    (((n:ℝ)/q)^r)^(4*p) ≤ n.choose q := by
  rw [← pow_mul,← he,div_pow,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast binomial q n hn

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (p q r : ℕ)

theorem scaled (hp : 0 < p) (hq : 0 < q) (he : q = r * (4*p))
    {h b : ℝ} (hh : 0 ≤ h) (hb : 0 < b)
    (s : Finset I) (hs : ∀ i ∈ s, singular A i ≤ h) (hn : q ≤ s.card) :
    (s.card:ℝ)^r * pressure A p 0 ≤
      (q:ℝ)^r * Real.sqrt ((h/b)^q) * reference A p q b := by
  have hw := extract A p q hp (le_refl q) hh hb s hs (extracted_scale hq he hn)
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [← mul_assoc,div_pow,mul_div_cancel₀ _ (by positivity : (q:ℝ)^r ≠ 0)]

theorem count_moment (hp : 0 < p) (hq : 0 < q) (he : q = r * (4*p))
    {d : ℕ} (hd : d ≤ q) {h b : ℝ} (hh : 0 ≤ h) (hb : 0 < b) (hle : h ≤ b)
    (s : Finset I) (hs : ∀ i ∈ s, singular A i ≤ h) (hn : d ≤ s.card) :
    (s.card:ℝ)^r * pressure A p 0 ≤
      (q:ℝ)^r * Real.sqrt ((h/b)^d) * reference A p q b := by
  by_cases hu : q ≤ s.card
  · apply (scaled A p q r hp hq he hh hb s hs hu).trans
    apply mul_le_mul_of_nonneg_right _ (reference_nn _ _ _ _)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_le_pow_of_le_one
      (div_nonneg hh hb.le) ((div_le_one hb).mpr hle) hd)) (by positivity)
  · have ht : (1:ℝ)^(4*p) ≤ (s.card.choose d:ℝ) := by
      rw [one_pow]
      exact_mod_cast (show 1 ≤ s.card.choose d from Nat.choose_pos hn)
    have hw := extract A p q hp hd hh hb s hs ht
    rw [one_mul] at hw
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (le_of_not_ge hu)) _)
      hw (pressure_nonneg _ _ _) (by positivity)

#print axioms XuGap.WardDefect.extracted_scale
#print axioms XuGap.WardDefect.scaled
#print axioms XuGap.WardDefect.count_moment

end XuGap.WardDefect
