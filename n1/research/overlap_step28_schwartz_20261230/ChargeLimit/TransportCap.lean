import ChargeLimit.TransportPrice

/-! An explicit pre-ratio enlargement pays for replacing bare stencils and projecting the high remainder. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

def cap (B : ℝ) := 16*B^3

variable {B A D : ℝ}

lemma cost_raw (hb : 1 ≤ B) : B ≤ cap B := by
  have ht := pow_le_pow_right₀ hb (by decide : 1 ≤ (3:ℕ))
  rw [pow_one] at ht
  unfold cap
  linarith

lemma cost_proj (hb : 1 ≤ B) (ha : 0 ≤ A) (hu : A ≤ B) :
    (1 + A + 8*A*A) * B ≤ cap B := by
  have h : A*A ≤ B*B := mul_self_le_mul_self ha hu
  calc
    _ ≤ (1 + B + 8*B*B) * B :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    _ ≤ _ := by
      unfold cap
      have h₂ := pow_le_pow_right₀ hb (by decide : 2 ≤ (3:ℕ))
      have h₁ := pow_le_pow_right₀ hb (by decide : 1 ≤ (3:ℕ))
      rw [pow_one] at h₁
      nlinarith [pow_nonneg (by linarith : 0 ≤ B) 3]

lemma cost_change (hb : 1 ≤ B) (hu : A ≤ B)
    (hd : 0 ≤ D) (hv : D ≤ B) :
    B + A * (B * (9 * D)) ≤ cap B := by
  have hp : 0 ≤ B := by linarith
  have h := mul_le_mul hu (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 9)) hp)
      (by positivity) hp
  unfold cap
  have h₁ := pow_le_pow_right₀ hb (by decide : 1 ≤ (3:ℕ))
  rw [pow_one] at h₁
  nlinarith [pow_nonneg hp 3]

lemma cost_lift (hb : 1 ≤ B) (hd : 0 ≤ D) (hv : D ≤ B)
    (hl : Ratio (cap B) L) : B/L * (9*D) ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hl.lpos]
  have he := cost_change hb (A:=1) hb hd hv
  linarith [hl.layer,hl.one]

lemma decay_scaled {B L X Y : ℝ} (hl : 0 < L) :
    Real.sqrt L * X ≤ B/L * Y ↔ X ≤ decay B L * Y := by
  rw [mul_comm (Real.sqrt L),← le_div_iff₀ (Real.sqrt_pos.mpr hl)]
  rw [decay]
  have hs := Real.sqrt_pos.mpr hl
  field_simp

end ChargeLimit.Transport
