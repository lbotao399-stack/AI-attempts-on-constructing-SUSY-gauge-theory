import XuGap.ActualStationaryInheritedBudgetAdd948

/-! Use the actual least common row/column budget of one finite-site
countable family, not a freely chosen history majorant. -/
noncomputable section
namespace XuGap.ActualStationaryCanonicalMass948
open scoped BigOperators Matrix
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryGeneratedBudget948
open XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryInheritedBudgetAdd948
variable {X L R:Type*} [Fintype X] [Nonempty X]

def rowMass {k:ℕ} (A:Family X X L k) (d:X→X→ℝ) (a:ℝ) (x:X):ℝ :=
  ∑ y,∑' l,cost A d a x y l

def colMass {k:ℕ} (A:Family X X L k) (d:X→X→ℝ) (a:ℝ) (y:X):ℝ :=
  ∑ x,∑' l,cost A d a x y l

def actualMass {k:ℕ} (A:Family X X L k) (d:X→X→ℝ) (a:ℝ):ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty (rowMass A d a))
      (Finset.univ.sup' Finset.univ_nonempty (colMass A d a))

theorem actual_mass_budget {k:ℕ} (A:Family X X L k) (d:X→X→ℝ) (a:ℝ)
    (hS:∀ x y,Summable (cost A d a x y)) : budget A d a (actualMass A d a) := by
  refine ⟨hS,?_,?_⟩
  · intro x
    exact le_trans (Finset.le_sup' (rowMass A d a) (Finset.mem_univ x)) (le_max_left _ _)
  · intro y
    exact le_trans (Finset.le_sup' (colMass A d a) (Finset.mem_univ y)) (le_max_right _ _)

theorem mass_le_of_budget {k:ℕ} (A:Family X X L k) (d:X→X→ℝ) (a C:ℝ)
    (h:budget A d a C) : actualMass A d a≤C := by
  unfold actualMass
  apply max_le
  · exact Finset.sup'_le _ _ (fun x _=>h.2.1 x)
  · exact Finset.sup'_le _ _ (fun y _=>h.2.2 y)

theorem actual_mass_add_step {k:ℕ} (A:Family X X L k) (B:Family X X R k)
    (d:X→X→ℝ) (a C D q:ℝ) (hD:0≤D) (hq:q≤1/2)
    (ha:budget A d a C) (hb:budget B d a (q*D)) :
    actualMass (addFamily A B) d a≤C+D/2 :=
  mass_le_of_budget _ _ _ _ (actual_budget_step A B d a C D q hD hq ha hb)

end XuGap.ActualStationaryCanonicalMass948
end

#print axioms XuGap.ActualStationaryCanonicalMass948.actual_mass_budget
#print axioms XuGap.ActualStationaryCanonicalMass948.mass_le_of_budget
#print axioms XuGap.ActualStationaryCanonicalMass948.actual_mass_add_step
