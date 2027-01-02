import TargetThinPressure.Restore

/-! A deleted partner saves one power of the mass. The two alternatives add with relative weights one and t. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

theorem recover_mixed (hc : IsCutoff c) {t B : ℝ} (ht : 0 < t) (hb : 0 ≤ B)
    (h : ∀ P : List (Component N), variation β c (fun _ => word P) ≤
      (t⁻¹) ^ (P.length / 2) * B)
    (P w : List (Component N)) :
    mixed β c P w ≤ (1+t) ^ countCuts w [] * ((t⁻¹) ^ ((P.length+w.length)/2) * B) := by
  generalize hw : w.length = n
  induction n using Nat.strong_induction_on generalizing P w with
  | h n ih =>
    cases w with
    | nil => simpa [plain, countCuts, ← hw] using h P
    | cons i w =>
      have hl : w.length + 1 = n := hw
      have hn : w.length < n := by omega
      have a := ih w.length hn (P ++ [i]) w rfl
      rw [List.length_append, List.length_singleton, show P.length + 1 + w.length =
        P.length + n by omega] at a
      rw [countCuts,List.append_nil]
      by_cases hi : partner i ∈ w
      · rw [if_pos hi, pow_succ]
        have b : mass β c (preRaw P (deriv (Sum.inl (partner i)) (centers w))) ≤
            (1+t) ^ countCuts w [] * ((t⁻¹) ^ ((P.length+n)/2-1) * B) := by
          apply deletion_le (by positivity)
          intro v hv he _
          refine (ih v.length (by omega) P v rfl).trans ?_
          rw [show (P.length+v.length)/2 = (P.length+n)/2-1 by omega]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith) (fewer hv)) (by positivity)
        refine (reverse_cost hc P w i).trans ((add_le_add a b).trans ?_)
        have hw' : 0 < w.length := List.length_pos_of_mem hi
        have he : (t⁻¹)^((P.length+n)/2-1) = t * (t⁻¹)^((P.length+n)/2) := by
          conv => rhs; rw [show (P.length+n)/2 = (P.length+n)/2-1+1 by omega, pow_succ']
          rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
        rw [he]
        exact le_of_eq (by ring)
      · rw [if_neg hi,add_zero,← no_cost P w i hi]
        exact a

end
end TargetThinPressure

#print axioms TargetThinPressure.recover_mixed
