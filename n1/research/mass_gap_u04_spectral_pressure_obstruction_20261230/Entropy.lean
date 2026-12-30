import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Logarithmic loss charged only to the effective count, without counting UV coordinates. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Real Finset
variable {A B H L R s m t u x : ℝ} {k p : ℕ}

theorem log_change (ha : 0 < A) (hb : A ≤ B) (hc : B ≤ A + H) (hl : B ≤ A * exp L) :
    log B - log A ≤ (L+1) * (H/B) := by
  have hp := ha.trans_le hb
  have he : log B - log A ≤ L := by
    have e := Real.log_le_log hp hl
    rw [Real.log_mul ha.ne' (exp_pos L).ne',Real.log_exp] at e
    linarith
  have ht : (log B-log A)*A ≤ B-A := by
    have r := Real.log_le_sub_one_of_pos (div_pos hp ha)
    rw [Real.log_div hp.ne' ha.ne',show B/A-1 = (B-A)/A by rw [sub_div,div_self ha.ne']] at r
    exact (le_div_iff₀ ha).mp r
  have h₁ := Real.log_le_log ha hb
  have h₂ : 0 ≤ L := by linarith
  have e := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hb)
  rw [← mul_div_assoc,le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ L+1 by linarith)]

theorem log_factors {ι : Type} [Fintype ι] (f g : ι → ℝ)
    (ha : ∀ i, 0 < f i) (hb : ∀ i, f i ≤ g i)
    (hc : ∀ i, g i ≤ f i + H) (hl : ∀ i, g i ≤ f i * exp L) :
    log (∏ i, g i) - log (∏ i, f i) ≤ (L+1) * ∑ i, H/g i := by
  rw [Real.log_prod univ g (fun i _ => ((ha i).trans_le (hb i)).ne'),
    Real.log_prod univ f (fun i _ => (ha i).ne'),← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun i _ => log_change (ha i) (hb i) (hc i) (hl i)

#print axioms SoftRank.log_change
#print axioms SoftRank.log_factors

end SoftRank
end
