import ChargeLimit.ChannelError

/-! Pre-ratio constants for one marked step. The scale is the child-to-parent length ratio. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

structure Ratio (C L : ℝ) : Prop where
  one : 1 ≤ C
  large : (4*C)^1000 ≤ L

lemma schedule_ratio {j : ℕ} (hj : 1 ≤ j) (hc : (j:ℝ) ≤ C)
    (hl : (4*C)^(1000*j) ≤ L) : Ratio C L := by
  have h : 1 ≤ C := (show (1:ℝ) ≤ j by exact_mod_cast hj).trans hc
  exact ⟨h,(pow_le_pow_right₀ (by linarith : 1 ≤ 4*C)
    (by omega : 1000 ≤ 1000*j)).trans hl⟩

namespace Ratio

lemma cpos (h : Ratio C L) : 0 < C := zero_lt_one.trans_le h.one

lemma power (h : Ratio C L) {k : ℕ} (hk : k ≤ 1000) : (4*C)^k ≤ L :=
  (pow_le_pow_right₀ (by linarith [h.one] : 1 ≤ 4*C) hk).trans h.large

lemma layer (h : Ratio C L) : 12*C ≤ L := by
  have hc := h.one
  have h₂ := h.power (k:=2) (by decide)
  nlinarith

lemma lpos (h : Ratio C L) : 0 < L := by linarith [h.layer,h.one]
lemma base (h : Ratio C L) : 1 ≤ L := by linarith [h.layer,h.one]

lemma small (h : Ratio C L) : C/L ≤ 1/4 := by
  rw [div_le_iff₀ h.lpos]
  linarith [h.layer,h.one]

lemma gain (h : Ratio C L) : 4*C/L ≤ 1/3 := by
  rw [div_le_iff₀ h.lpos]
  linarith [h.layer]

lemma budget (h : Ratio C L) : (400*C^2)^10 ≤ L := by
  have hp : 400*C^2 ≤ (4*C)^5 := by
    have ht := pow_le_pow_right₀ h.one (by decide : 2 ≤ (5:ℕ))
    rw [mul_pow]
    nlinarith [sq_nonneg C]
  apply (pow_le_pow_left₀ (by positivity) hp 10).trans
  rw [← pow_mul]
  exact h.power (by decide)

end Ratio

end ChargeLimit.Transport
