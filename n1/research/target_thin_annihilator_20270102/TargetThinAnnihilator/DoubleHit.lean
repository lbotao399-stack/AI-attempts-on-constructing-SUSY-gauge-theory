import TargetThinAnnihilator.Incidence

/-! A rejected edge meets two different occurrences, in their order in the word. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable {α : Type*} (S : α → List n) (F : α → Grass n)
omit [Fintype n] in
theorem double_hit (i j : n) (w : List α) {R : α → α → Prop}
    (hw : w.Pairwise R) (h : 1 < hits S i j w) :
    ∃ a ∈ w, ∃ b ∈ w, R a b ∧ touches S a i j ∧ touches S b i j := by
  induction w with
  | nil => simp [hits] at h
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.pairwise_cons.mp hw
    rw [hits] at h
    split at h
    next hh =>
      have hn : ¬ ¬ (i ∈ region S w ∨ j ∈ region S w) := by
        intro he
        have := (hits_zero S i j w).mpr he
        omega
      have hb := not_not.mp hn
      simp only [region, List.mem_flatMap] at hb
      rcases hb with ⟨b, hb, hi⟩ | ⟨b, hb, hj⟩
      · exact ⟨a, .head _, b, .tail _ hb, ha b hb, hh, Or.inl hi⟩
      · exact ⟨a, .head _, b, .tail _ hb, ha b hb, hh, Or.inr hj⟩
    next =>
      obtain ⟨b, hb, c, hc, hbc⟩ := ih hw h
      exact ⟨b, .tail _ hb, c, .tail _ hc, hbc⟩

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.double_hit
