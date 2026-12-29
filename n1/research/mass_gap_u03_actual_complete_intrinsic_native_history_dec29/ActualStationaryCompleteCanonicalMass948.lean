import XuGap.ActualStationaryCompleteFamilyAdd948

/-! Use the actual least common row/column budget of one finite-site
countable family, not a freely chosen history majorant. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteCanonicalMass948
open scoped BigOperators Matrix
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryCompleteFamilyAdd948
variable {X M L R:Type*} [Fintype X] [Nonempty X]

def rowMass {k:ℕ} (A:Family X M L k) (d:X→X→ℝ) (ρ:X→M→ℝ) (a:ℝ) (x:X):ℝ :=
  ∑ y,∑' l,cost A d ρ a x y l

def colMass {k:ℕ} (A:Family X M L k) (d:X→X→ℝ) (ρ:X→M→ℝ) (a:ℝ) (y:X):ℝ :=
  ∑ x,∑' l,cost A d ρ a x y l

def actualMass {k:ℕ} (A:Family X M L k) (d:X→X→ℝ) (ρ:X→M→ℝ) (a:ℝ):ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty (rowMass A d ρ a))
      (Finset.univ.sup' Finset.univ_nonempty (colMass A d ρ a))

theorem actual_mass_budget {k:ℕ} (A:Family X M L k) (d:X→X→ℝ) (ρ:X→M→ℝ) (a:ℝ)
    (hS:∀ x y,Summable (cost A d ρ a x y)) : budget A d ρ a (actualMass A d ρ a) := by
  refine ⟨hS,?_,?_⟩
  · intro x
    exact le_trans (Finset.le_sup' (rowMass A d ρ a) (Finset.mem_univ x)) (le_max_left _ _)
  · intro y
    exact le_trans (Finset.le_sup' (colMass A d ρ a) (Finset.mem_univ y)) (le_max_right _ _)

theorem mass_le_of_budget {k:ℕ} (A:Family X M L k) (d:X→X→ℝ) (ρ:X→M→ℝ) (a C:ℝ)
    (h:budget A d ρ a C) : actualMass A d ρ a≤C := by
  unfold actualMass
  apply max_le
  · exact Finset.sup'_le _ _ (fun x _=>h.2.1 x)
  · exact Finset.sup'_le _ _ (fun y _=>h.2.2 y)

theorem actual_mass_add_step {k:ℕ} (A:Family X M L k) (B:Family X M R k)
    (d:X→X→ℝ) (ρ:X→M→ℝ) (a C D q:ℝ) (hD:0≤D) (hq:q≤1/2)
    (ha:budget A d ρ a C) (hb:budget B d ρ a (q*D)) :
    actualMass (addFamily A B) d ρ a≤C+D/2 :=
  mass_le_of_budget _ _ _ _ _ (actual_budget_step A B d ρ a C D q hD hq ha hb)

end XuGap.ActualStationaryCompleteCanonicalMass948
end

#print axioms XuGap.ActualStationaryCompleteCanonicalMass948.actual_mass_budget
#print axioms XuGap.ActualStationaryCompleteCanonicalMass948.mass_le_of_budget
#print axioms XuGap.ActualStationaryCompleteCanonicalMass948.actual_mass_add_step
