import TargetThinAnnihilator.Deleted
import TargetThinAnnihilator.Survivors

/-! Recover raw prefixes from ordered centered measurements. Only subwords of the same parity are needed. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
theorem mixed_bound (hc : IsCutoff c) {B : ℝ} (hb : 0 ≤ B)
    (P w : List (Component N))
    (h : ∀ l : List (Component N), l.Sublist (P ++ w) → preserves (P ++ w) l →
      l.length % 2 = (P.length + w.length) % 2 → mixed β c [] l ≤ B) :
    mixed β c P w ≤ 2 ^ countCuts P w * B := by
  induction P using List.reverseRecOn generalizing w with
  | nil =>
    simp only [countCuts, pow_zero, one_mul]
    exact h w (by simp) (by simpa [preserves] using (show ∀ j ∈ w, partner j ∉ w → j ∈ w from fun _ hj _ => hj)) (by simp)
  | append_singleton P i ih =>
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at h
    have h₁ := ih (i::w) (fun l hl keep he => h l hl keep (by rw [List.length_cons] at he; omega))
    rw [count_snoc]
    by_cases hi : partner i ∈ w
    · have h₂ := reduce_cost (β := β) hc P w i
      refine h₂.trans ?_
      rw [if_pos hi, pow_succ]
      have hq : mass β c (preRaw P (deriv (Sum.inl (partner i)) (centers w))) ≤
          (2:ℝ)^countCuts P (i::w) * B := by
        apply deletion_le (by positivity)
        intro v hv hl hm
        have hs : v.Sublist (i::w) := hv.cons i
        refine (ih v (fun l he keep hp => h l (he.trans (hs.append_left P))
          (preserve_drop hi hv hm keep) (by omega))).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (count_mono P hs)) hb
      exact (add_le_add h₁ hq).trans (le_of_eq (by ring))
    · rw [if_neg hi, add_zero, no_cost P w i hi]
      exact h₁

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.mixed_bound
