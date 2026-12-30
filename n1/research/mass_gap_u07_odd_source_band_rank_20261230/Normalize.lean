import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separate the inverse test count from the price per center and the upper error. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000


theorem pay_normalized {p k a c d M z w e b : ℝ} (hz : 0 < k)
    (ha : 0 < a) (hm : a*k ≤ M) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hw : w ≤ c*k) (hq : z ≤ c*k) (he : e ≤ d*k)
    (h : p * (M^2/16) ≤ z + b*w + M*e) :
    p ≤ 16*((1+b)*c/(a^2*k)+d/a) := by
  have hm' := lt_of_lt_of_le (mul_pos ha hz) hm
  have h₁ : p * (M^2/16) ≤ (1+b)*c*k + M*(d*k) := by
    refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left he hm'.le))
    exact (add_le_add hq (mul_le_mul_of_nonneg_left hw hb)).trans_eq (by ring)
  have h₂ : (1+b)*c*k ≤ ((1+b)*c/(a^2*k)) * M^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity : 0 ≤ a*k) hm 2) (by positivity : 0 ≤ (1+b)*c/(a^2*k)))
    exact le_of_eq (by field_simp; ring)
  have h₃ : M*(d*k) ≤ (d/a)*M^2 := by
    have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ M*d/a by positivity)
    calc
      M*(d*k) = M*d/a*(a*k) := by field_simp; ring
      _ ≤ M*d/a*M := ht
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show 0 < M^2/16 by positivity)
  exact h₁.trans ((add_le_add h₂ h₃).trans_eq (by ring))

theorem pay_three {p k a c d M z w e b g : ℝ} (hz : 0 < k)
    (ha : 0 < a) (hm : a*k ≤ M) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hw : w ≤ c*k) (hq : z ≤ c*k) (he : e ≤ d*k)
    (h : p * (M^2/16) ≤ z + b*w + M*e)
    (hg : (1+b)*c ≤ g*k) :
    p ≤ 16*(g/a^2+d/a) := by
  refine (pay_normalized hz ha hm hc hd hb hw hq he h).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
  rw [div_mul_eq_div_div,div_le_iff₀ hz]
  exact (div_le_div_of_nonneg_right hg (sq_nonneg a)).trans_eq (by ring)

#print axioms ParityRank.pay_normalized
#print axioms ParityRank.pay_three

end ParityRank
end
