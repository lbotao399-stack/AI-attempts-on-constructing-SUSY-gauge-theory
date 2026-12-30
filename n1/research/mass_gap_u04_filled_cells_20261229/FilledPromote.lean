import XuGap.FilledSheet
import XuGap.FilledChange

/-!
# From the raw step to output at the extraction radius

This is where we can pay the larger, fixed radius even at very
high levels. The next step only needs the smaller moving one.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ : Type} {S : Scale} (O : Onset S) {l : ℕ} {ρ b : ℝ}

theorem Onset.late_cap (h : O.start ≤ l) :
    gain (S.A l) (S.T l) * ((S.T l + 2) * O.cap (l+1)) ≤ O.mixed l := by
  have hT := S.hT l
  have hcap : O.cap (l+1) ≤ 1 := by
    rw [Onset.cap, if_neg (show ¬ l+1 < O.start by omega)]
    exact exp_le_one_iff.mpr <| neg_nonpos.mpr (S.apos _)
  rw [Onset.mixed, if_neg (not_lt_of_ge h), gain, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hc := mul_le_of_le_one_right (by positivity : 0 ≤ S.T l + 2) hcap
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

theorem Onset.promote (D : Sheet Λ) (z : D.root) (s : Finset D.index)
    (hs : (↑s : Set D.index) ⊆ D.crossSet z)
    (hb : 0 ≤ b) (hρ : 0 < ρ) (ha : O.start ≤ l → separated D S l)
    (hraw : ∑ i ∈ s, price (O.radius ρ (l+1)) 4 (D.x i) ≤
      (S.T l + 2) * (b * O.cap (l+1))) :
    ∑ i ∈ s, price (O.radius ρ 0) 2 (D.x i) ≤ b * O.mixed l := by
  by_cases h : l < O.start
  · have he : O.radius ρ 0 = O.radius ρ (l+1) := by
      unfold Onset.radius
      rw [max_eq_right (Nat.zero_le O.start), max_eq_right (show l+1 ≤ O.start by omega)]
    rw [he]
    refine (Finset.sum_le_sum fun i _ =>
      price_mono (O.radius_pos hρ (l+1)).le le_rfl (by norm_num : (2:ℝ) ≤ 4) (D.x i)).trans
        (hraw.trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (O.early_cap h) hb
  · have h' := le_of_not_gt h
    calc
      _ ≤ ∑ i ∈ s, gain (S.A l) (S.T l) * price (O.radius ρ (l+1)) 4 (D.x i) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        obtain ⟨m, hm, hk, hn⟩ := ha h' z i (hs hi)
        exact mixed_price (D.x i) (O.radius_pos hρ (l+1)).le (O.radius_pos hρ 0).le
          (O.radius_fixed hρ.le h') (S.hT l) S.hp (S.Hpos _)
          (by exact_mod_cast hm : (2:ℝ) ≤ m) hk hn (O.reserve _ h')
      _ ≤ gain (S.A l) (S.T l) * ((S.T l + 2) * (b * O.cap (l+1))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hraw (gain_pos _ (S.hT _)).le
      _ = b * (gain (S.A l) (S.T l) * ((S.T l + 2) * O.cap (l+1))) := by ring
      _ ≤ b * O.mixed l := mul_le_mul_of_nonneg_left (O.late_cap h') hb

#print axioms XuGap.Filled.Onset.late_cap
#print axioms XuGap.Filled.Onset.promote

end XuGap.Filled
