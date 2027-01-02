import TargetThinPressure.Mixed

/-! The loss counts paired positions. Repeated centered letters vanish without imposing a simplicity condition on the gauge field. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinVolume (vacuum)

theorem matched_variation (β : ℝ) (hc : IsCutoff c)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (w : List (Component N)) :
    centeredPrice β c w ≤ (1+t)^countCuts w [] *
      ((t⁻¹)^(w.length/2) * (ratio N β hc t * ‖vacuum N β c‖)) := by
  have h := recover_mixed hc ht
    (mul_nonneg (ratio_nonneg N β hc ht.le hu) (norm_nonneg (vacuum N β c)))
    (raw_variation β hc ht hu) [] w
  rw [List.length_nil, zero_add, phased] at h
  exact h

theorem centered_variation (β : ℝ) (hc : IsCutoff c)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    {q : ℕ} (w : List (Component N)) (hw : w.length ≤ q) :
    centeredPrice β c w ≤
      ((1+t⁻¹)^(q/2) * ratio N β hc t) * ‖vacuum N β c‖ := by
  have hr := ratio_nonneg N β hc ht.le hu
  by_cases hd : w.Nodup
  · refine (matched_variation β hc ht hu w).trans ?_
    rw [mul_assoc,← mul_assoc _ _ (ratio N β hc t * _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₁ := pow_le_pow_right₀ (show 1 ≤ 1+t by linarith) (count_half hd)
    refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (inv_nonneg.mpr ht.le) (w.length/2))).trans ?_
    rw [← mul_pow, add_mul, one_mul, mul_inv_cancel₀ ht.ne', add_comm]
    exact pow_le_pow_right₀ (by simp [ht.le]) (Nat.div_le_div_right hw)
  · change variation β c (fun _ => foldAux (charge N) (w.map X).prod) ≤ _
    rw [← phased, mixed, centers_repeat hd]
    simpa [mass,preRaw] using
      (show 0 ≤ ((1+t⁻¹)^(q/2) * ratio N β hc t) * ‖vacuum N β c‖ by positivity)

end
end TargetThinPressure

#print axioms TargetThinPressure.matched_variation
#print axioms TargetThinPressure.centered_variation
