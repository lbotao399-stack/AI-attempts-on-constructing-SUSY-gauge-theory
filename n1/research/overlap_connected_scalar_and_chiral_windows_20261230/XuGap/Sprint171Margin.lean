import XuGap.Sprint171Window

/-! Consequences for nonzero ξ and for an actual shared-history margin.
The joint statement uses only projections of the Ward-sector conclusion. -/
noncomputable section
open Finset Filter Topology MeasureTheory XuGap.Sprint110
namespace XuGap.Sprint171
variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
  {v : Λ → ℂ} {ξ : ℂ} {H : ℕ → ℕ}

def budget {n : ℕ} (P : Record n) (H : ℕ → ℕ) (l : Stage) : ℝ :=
  ∑ x ∈ roster n (H l.1), ‖terminalAt P l x‖

/-- A period-independent cost fails at either order separately.
The proof first buys a *fixed* R using the proposed budget B. -/
theorem escapes {n : ℕ} {P : Record n} (h : Selected P μ v) (b : Charges P H)
    (hn : n = 3 ∨ n = 5) (hsq : ∀ᵐ t ∂μ, v t ^ 2 = ξ) (hξ : ξ ≠ 0)
    (B : ℝ) : ∃ R : ℕ, ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      R < H i ∧ B < ‖∑ x ∈ box n R, terminalAt P (i,j) x‖ ∧ B < budget P H (i,j) := by
  have hp : 0 < ‖connected ξ n‖ := by
    apply norm_pos_iff.mpr
    rcases hn with rfl | rfl <;> norm_num [connected, hξ]
  obtain ⟨R, hR⟩ := exists_nat_gt ((B + (b.cost + 1)) / ‖connected ξ n‖)
  have hpow : (R : ℝ) ≤ (2*(R : ℝ)+1)^(3*n) := by
    have hr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    exact (show (R : ℝ) ≤ 2*(R : ℝ)+1 by linarith).trans
      (le_self_pow₀ (by linarith) (by omega))
  have hlt := lt_of_lt_of_le ((div_lt_iff₀ hp).mp hR) (mul_le_mul_of_nonneg_right hpow hp.le)
  refine ⟨R, ?_⟩
  filter_upwards [h.fixed_window b (by omega) hsq R (show (0 : ℝ) < 1 by norm_num)] with i hi
  filter_upwards [hi] with j hj
  obtain ⟨hfit, _, hl, hm, _, hu⟩ := hj
  have ht := lt_trans (lt_sub_iff_add_lt.mpr hlt) hl
  exact ⟨hfit, ht, ht.trans_le (hm.trans hu)⟩

/-- Supply the last four conjuncts of
NativeGWActualWardSector947.actual_shared_history_Ward_sector, i.e.
its projection .2.2, with r the original lower-margin quotient.
The two onsets are shared by the two derivative orders. -/
theorem shared_margin {P₄ : Record 3} {P₆ : Record 5}
    (h₄ : Selected P₄ μ v) (h₆ : Selected P₆ μ v)
    (b₄ : Charges P₄ H) (b₆ : Charges P₆ H)
    {Good : Λ → Prop} {r : ℝ} (hr : 0 < r)
    (hw : r ≤ ξ.re ∧ 0 < ξ.re ∧ ξ.im = 0 ∧
      (∀ᵐ t ∂μ, Good t ∧ v t ^ 2 = ξ ∧ v t ≠ 0))
    (R : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, R < H i ∧
      (2*(R : ℝ)+1)^9 * (2*r^2) - (b₄.cost + ε) <
        ‖∑ x ∈ box 3 R, terminalAt P₄ (i,j) x‖ ∧
      (2*(R : ℝ)+1)^15 * (16*r^3) - (b₆.cost + ε) <
        ‖∑ x ∈ box 5 R, terminalAt P₆ (i,j) x‖ := by
  have hs : ∀ᵐ t ∂μ, v t ^ 2 = ξ := hw.2.2.2.mono fun _ ht => ht.2.1
  have hr' : r ≤ ‖ξ‖ := hw.1.trans (Complex.re_le_norm _)
  filter_upwards [fourth h₄ b₄ hs R he, sixth h₆ b₆ hs R he] with i hi hi'
  filter_upwards [hi, hi'] with j hj hj'
  refine ⟨hj.1, lt_of_le_of_lt ?_ hj.2.2.1, lt_of_le_of_lt ?_ hj'.2.2.1⟩ <;> gcongr

end XuGap.Sprint171

#print axioms XuGap.Sprint171.escapes
#print axioms XuGap.Sprint171.shared_margin
