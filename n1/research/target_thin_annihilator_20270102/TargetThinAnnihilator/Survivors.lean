import TargetThinAnnihilator.Partners

/-! An unpaired label of the original list cannot be lost in an auxiliary contraction. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def preserves (w l : List (Component N)) :=
  ∀ j ∈ w, partner j ∉ w → j ∈ l

theorem preserve_drop {P w v l : List (Component N)} {i : Component N}
    (hi : partner i ∈ w) (hv : v.Sublist w) (hm : ∀ j ∈ w, j ≠ partner i → j ∈ v)
    (h : preserves (P ++ v) l) : preserves (P ++ i :: w) l := by
  intro j hj hn
  apply h
  · rw [List.mem_append, List.mem_cons] at hj
    rw [List.mem_append]
    rcases hj with he | rfl | he
    · exact Or.inl he
    · exact (hn (List.mem_append_right _ (.tail _ hi))).elim
    · right
      apply hm _ he
      intro heq
      rw [heq, partner_partner] at hn
      exact hn (List.mem_append_right _ (.head _))
  · exact fun he => hn (((hv.cons i).append_left P).subset he)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.preserves
#print axioms TargetThinAnnihilator.preserve_drop
