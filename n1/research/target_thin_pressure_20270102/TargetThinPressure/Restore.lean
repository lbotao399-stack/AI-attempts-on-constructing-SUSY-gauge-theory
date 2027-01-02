import TargetThinPressure.Ratio
import TargetThinPolynomials.Replace

/-! Restoring a centered letter to the mixed list costs at most one deletion. Keeping the order allows the bound to count only actual partners. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

theorem reverse_cost (hc : IsCutoff c) (P w : List (Component N)) (i : Component N) :
    mixed β c P (i :: w) ≤ mixed β c (P ++ [i]) w +
      mass β c (preRaw P (deriv (Sum.inl (partner i)) (centers w))) := by
  unfold mixed mass
  rw [← integral_add (fused_integrable hc β _).norm (fused_integrable hc β _).norm]
  refine integral_mono (fused_integrable hc β _).norm
    ((fused_integrable hc β _).norm.add (fused_integrable hc β _).norm) fun U => ?_
  change ‖fused β c U _‖ ≤ ‖fused β c U _‖ + ‖fused β c U _‖
  rw [peel_end]
  refine (norm_le_norm_sub_add _ (edgePhase i w * fused β c U
    (preRaw P (deriv (Sum.inl (partner i)) (centers w))))).trans ?_
  rw [norm_mul,edgePhase_norm,one_mul]

theorem fewer {v w : List (Component N)} (h : v.Sublist w) :
    countCuts v [] ≤ countCuts w [] := by
  induction h with
  | slnil => exact le_rfl
  | cons i _ ih => rw [countCuts]; exact ih.trans (Nat.le_add_right _ _)
  | cons_cons i h ih =>
    simp only [countCuts, List.append_nil]
    apply Nat.add_le_add ih
    split
    next he => rw [if_pos (h.subset he)]
    next => omega

end
end TargetThinPressure

#print axioms TargetThinPressure.reverse_cost
#print axioms TargetThinPressure.fewer
