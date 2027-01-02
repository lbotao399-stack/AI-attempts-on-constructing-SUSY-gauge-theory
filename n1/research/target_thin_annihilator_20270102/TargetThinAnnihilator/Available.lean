import TargetThinAnnihilator.Layers

/-! No edge may use a generator twice. The remaining coordinates suffice, even for a degenerate form. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable (f : Grass n →ₗ[ℂ] ℂ)
def available (M : Matrix n n ℂ) (s : Finset n) (P : List n) : Prop :=
  ∀ i j, M i j ≠ 0 → (i ∈ s ∨ i ∈ P) ∧ (j ∈ s ∨ j ∈ P)

omit [Fintype n] in
theorem available_next {M : Matrix n n ℂ} {s : Finset n} {P : List n}
    (h : available M s P) (i j : n) :
    available M ((s.erase i).erase j) (P ++ [i,j]) := by
  intro u v he
  obtain ⟨hu,hv⟩ := h u v he
  simp only [Finset.mem_erase, List.mem_append, List.mem_cons, List.not_mem_nil]
  tauto

theorem remaining {M : Matrix n n ℂ} {s : Finset n} {P : List n}
    (h : available M s P) (k : ℕ) :
    layer f M P (k+1) =
    ∑ i ∈ s, ∑ j ∈ s.erase i, (M i j / 2) * layer f M (P ++ [i,j]) k := by
  rw [layer_succ]
  symm
  trans ∑ i ∈ s, ∑ j, (M i j / 2) * layer f M (P ++ [i,j]) k
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    by_cases he : M i j = 0
    · rw [he, zero_div, zero_mul]
    have hp : j ∈ P ∨ j = i := by
      have := (h i j he).2
      simp only [Finset.mem_erase] at hj
      tauto
    rw [layer_kill f M P k (Or.inr hp), mul_zero]
  · refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases he : M i j = 0
    · rw [he, zero_div, zero_mul]
    have hp := (h i j he).1.resolve_left hi
    rw [layer_kill f M P k (Or.inl hp), mul_zero]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.available
#print axioms TargetThinAnnihilator.available_next
#print axioms TargetThinAnnihilator.remaining
