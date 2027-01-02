import TargetThinOrders.Reverse

/-! A degree-free cutoff estimate in terms of coefficients of the original signed normalized integral. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
def bound (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (q : ℕ) : ℝ :=
  2^(q/2) * cost N β c (q/2)

theorem bound_nn (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (q : ℕ) :
    0 ≤ bound N β c q :=
  mul_nonneg (by positivity) (cost_nn N β hc _)

theorem centered_order (β : ℝ) (hc : IsCutoff c)
    {q : ℕ} (w : List (Component N)) (hw : w.length ≤ q) :
    centeredPrice β c w ≤ bound N β c q * ‖vacuum N β c‖ := by
  by_cases hd : w.Nodup
  · have hcard : w.length ≤ Fintype.card (Component N) := hd.length_le_card
    have h₂ := component_card_two N
    have base : 0 ≤ cost N β c (q/2) * ‖vacuum N β c‖ :=
      mul_nonneg (cost_nn _ _ hc _) (norm_nonneg _)
    have raw : ∀ P : List (Component N), P.length ≤ w.length →
        TargetThinGluino.variation β c (fun _ => word P) ≤
          cost N β c (q/2) * ‖vacuum N β c‖ := by
      intro P hl
      exact (variation_head β hc P (by omega)).trans
        (mul_le_mul_of_nonneg_right (cost_mono N β hc (Nat.div_le_div_right (hl.trans hw)))
          (norm_nonneg _))
    have a := bounded_mixed hc base raw [] w (by simp)
    rw [phased] at a
    rw [bound,mul_assoc]
    exact a.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) ((count_half hd).trans (Nat.div_le_div_right hw))) base)
  · change TargetThinGluino.variation β c (fun _ => foldAux (charge N) (w.map X).prod) ≤ _
    rw [← phased, mixed, centers_repeat hd]
    simpa [mass,preRaw] using
      (mul_nonneg (bound_nn N β hc q) (norm_nonneg (vacuum N β c)))

end
end TargetThinOrders

#print axioms TargetThinOrders.bound
#print axioms TargetThinOrders.bound_nn
#print axioms TargetThinOrders.centered_order
