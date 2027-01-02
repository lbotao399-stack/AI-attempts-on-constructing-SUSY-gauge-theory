import OddPhysical
import Paper.RetunedLimit

/-! # Exact comparison for odd products on the physical mixing block -/
namespace Paper.Occupied
open ConnectedCutoff
open scoped SchwartzMap
noncomputable section

/-- One fixed smooth cutoff works for all periods of the indicated form, all
odd orders, every pair of mixing matrices respecting statistics and every
choice of the two couplings. No limit in the gauge coupling is used. -/
theorem odd_bilinear_comparison :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ (δ : ℝ) (c : SU2 → ℝ), 0 < δ ∧ IsCutoff c ∧
      ∀ (M : ℕ+) (clip : YM.RG.Clip) (a β b t : ℝ), 0 < t → t ≤ δ →
      ∀ (Z W : Matrix Field Field ℂ),
      (∀ l m : Field, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0) →
      (∀ l m : Field, ¬ (l.fermionic ↔ m.fermionic) → W l m = 0) →
      ∀ {k : ℕ}, Odd k → ∀ (u : Fin k → Bool) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
      latticeCorrelation (N:=M*2*B) a β c Z (fun j => .bilinear (u j)) f = 0 ∧
      latticeCorrelation (N:=M*2*B) a 0 (actionCutoff t b (flowAction clip)) W
        (fun j => .bilinear (u j)) f = 0 ∧
      centered_test (N:=M*2*B) clip a β b c t Z W (fun j => .bilinear (u j)) f = 0 := by
  obtain ⟨B₀,H⟩ := odd_bilinear_regulators
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,he,h⟩ := H B hB
  let δ := min ε (1/2000)
  have hd : 0 < δ := lt_min he (by norm_num)
  have h1 : δ ≤ 1/2000 := min_le_right _ _
  have hs : δ ≤ ε := min_le_left _ _
  obtain ⟨hc,hc',_⟩ := unitBump_cutoff hd (h1.trans (by norm_num))
  refine ⟨δ,unitBump δ,hd,hc,fun M clip a β b t ht ht' Z W hZ hW k hk u f hf => ?_⟩
  have hL := h M a β (unitBump δ) (fun g hg =>
    (hc' g hg).trans ((half_le_self hd.le).trans hs)) Z
    (fun _ _ _ _ => hZ _ _ (by simp [Field.fermionic])) hk u f hf
  have hR := h M a 0 (actionCutoff t b (flowAction clip)) (by
    intro g hg
    exact (show size g ≤ t from le_of_not_gt fun hgt =>
      hg (if_neg (not_le_of_gt hgt))).trans (ht'.trans hs)) W
    (fun _ _ _ _ => hW _ _ (by simp [Field.fermionic])) hk u f hf
  refine ⟨hL,hR,?_⟩
  have hc0 := (centered_test_iff (N:=M*2*B) clip (smooth_finite_law hc) ht
    (ht'.trans h1) a β b Z W (fun j => .bilinear (u j)) f 0).mp
    (by simp only [hL,hR,sub_zero,norm_zero,le_refl])
  rw [zero_mul] at hc0
  exact norm_le_zero_iff.mp hc0

end
end Paper.Occupied
