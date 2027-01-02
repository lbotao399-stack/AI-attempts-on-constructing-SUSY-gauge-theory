import TargetThinAnnihilator.Tariff

/-! An admissible continuation has the prescribed number of different remaining coordinates. There is no test on repetitions. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable (f : Grass n →ₗ[ℂ] ℂ)
variable {v : List n → ℝ}
def orders (s : Finset n) (k : ℕ) (l : List n) : Prop :=
  l.Nodup ∧ (∀ u ∈ l, u ∈ s) ∧ l.length = 2*k

omit [Fintype n] in
theorem prepend {s : Finset n} {k : ℕ} {l : List n}
    {i j : n} (hi : i ∈ s) (hj : j ∈ s.erase i)
    (hl : orders ((s.erase i).erase j) k l) : orders s (k+1) (i :: j :: l) := by
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  obtain ⟨hd,hs,ht⟩ := hl
  have he (u : n) (hu : u ∈ l) : u ≠ j ∧ u ≠ i ∧ u ∈ s := by
    simpa only [Finset.mem_erase] using hs u hu
  refine ⟨?_, ?_, by simp only [List.length_cons]; omega⟩
  · have h₁ : i ∉ l := fun h => (he i h).2.1 rfl
    have h₂ : j ∉ l := fun h => (he j h).1 rfl
    simp [List.nodup_cons, hne.symm, h₁, h₂, hd]
  · intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hl
    · exact hi
    · exact hj'
    · exact (he u hl).2.2

theorem desc_step (m k : ℕ) :
    m.descFactorial (2 * (k+1)) =
    m * ((m-1) * (m-2).descFactorial (2*k)) := by
  rw [Nat.mul_succ]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_descFactorial_succ]
    cases m with
    | zero => simp
    | succ m => rw [Nat.succ_descFactorial_succ]; rfl

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.orders
#print axioms TargetThinAnnihilator.prepend
#print axioms TargetThinAnnihilator.desc_step
