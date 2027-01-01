import ChargeLimit.Bulk.Extrapolate

/-! The number of sampling points grows linearly in the volume. All changes of scale stay between one half and one. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open DiskJet (Region coefficient)
variable {n m k j : ℕ} {A B M : ℝ} {x : ℂ} {f g : ℂ → ℂ}

variable {v : ℕ} {b : ℝ}

lemma tail_small (hb : 0 < b) (hB : 0 ≤ B) (hk : B ≤ 4^k * (b/2)) (hv : 0 < v) :
    B^v * (1/4)^(k*v) ≤ b^v / 2 := by
  rw [pow_mul,← mul_pow]
  have hh : B * (1/4)^k ≤ b/2 := by
    rw [div_pow,one_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),mul_comm (b/2)]
    exact hk
  refine (pow_le_pow_left₀ (by positivity) hh v).trans ?_
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_self_pow₀ (by norm_num) hv.ne')

lemma sampling (hb : 0 < b) (hB : 0 ≤ B) (hk : B ≤ 4^k * (b/2)) (hK : 0 < k)
    (hv : 0 < v) (h : Region f 1 64 (B^v)) (hf : b^v ≤ ‖f 0‖) :
    (b/2/8^k)^v ≤ samples f (k*v) := by
  have ht := tail_small hb hB hk hv
  have hl := hf.trans (extrapolate h (Nat.mul_pos hK hv))
  have ha : (b/2)^v ≤ b^v/2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_self_pow₀ (by norm_num) hv.ne')
  rw [div_pow,← pow_mul,div_le_iff₀' (by positivity)]
  linarith only [ht,hl,ha]

theorem nodes (hb : 0 < b) (hB : 0 ≤ B) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : ℝ, 0 < a ∧ ∀ {v : ℕ}, 0 < v →
      ∀ {f : ℂ → ℂ}, Region f 1 64 (B^v) → b^v ≤ ‖f 0‖ → a^v ≤ samples f (k*v) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B/(b/2)) (by norm_num : (1:ℝ) < 4)
  have h := ((div_lt_iff₀ (half_pos hb)).mp hk).le
  have hl := h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ k)) (half_pos hb).le)
  exact ⟨k+1,by omega,b/2/8^(k+1),by positivity,
    fun {_} hv {_} he hg => sampling hb hB hl (by omega) hv he hg⟩

end ChargeLimit.Bulk
