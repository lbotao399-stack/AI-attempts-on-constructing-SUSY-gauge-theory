import TargetThinOrders.Variation

/-! A centered suffix can create contacts, each of which reduces the total order. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter Polynomial MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
theorem bounded_mixed (hc : IsCutoff c) {q : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ P : List (Component N), P.length ≤ q →
      TargetThinGluino.variation β c (fun _ => word P) ≤ B)
    (P w : List (Component N)) (hl : P.length + w.length ≤ q) :
    mixed β c P w ≤ 2 ^ countCuts w [] * B := by
  generalize hw : w.length = n at hl ⊢
  induction n using Nat.strong_induction_on generalizing P w with
  | h n ih =>
    cases w with
    | nil => simpa [plain, countCuts] using h P (by omega)
    | cons i w =>
      have he : w.length + 1 = n := hw
      have hn : w.length < n := by omega
      have a := ih w.length hn (P ++ [i]) w rfl (by simp only [List.length_append,List.length_singleton]; omega)
      rw [countCuts,List.append_nil]
      by_cases hi : partner i ∈ w
      · rw [if_pos hi, pow_succ]
        have b : mass β c (preRaw P (deriv (Sum.inl (partner i)) (centers w))) ≤
            2 ^ countCuts w [] * B := by
          apply deletion_le (by positivity)
          intro v hv he' _
          refine (ih v.length (by omega) P v rfl (by omega)).trans ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (fewer hv)) hb
        exact (reverse_cost hc P w i).trans ((add_le_add a b).trans_eq (by ring))
      · rw [if_neg hi,add_zero,← no_cost P w i hi]
        exact a

end
end TargetThinOrders

#print axioms TargetThinOrders.bounded_mixed
