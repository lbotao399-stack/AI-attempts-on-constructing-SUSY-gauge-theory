import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
namespace Step17Source.Occupied.Marked
noncomputable section
/-- Exactly three physical output colors share one positive weak radius
and one fixed local constant, with no volume supremum. -/
theorem actualOldNativeAnnularThreeColorRadius432(P:Fin 3→ℝ→ℝ→Prop)
    (h:∀c:Fin 3,∃r C:ℝ,0<r∧0≤C∧P c r C)
    (hmono:∀ c r C r' C', P c r C → 0 < r' → r' ≤ r → C ≤ C' → P c r' C'):
    ∃r C:ℝ,0<r∧0≤C∧∀c:Fin 3,P c r C:=by
  obtain ⟨r0,C0,hr0,hC0,h0⟩:=h 0
  obtain ⟨r1,C1,hr1,hC1,h1⟩:=h 1
  obtain ⟨r2,C2,hr2,hC2,h2⟩:=h 2
  let r:=min r0 (min r1 r2)
  let C:=max C0 (max C1 C2)
  have hr:0<r:=lt_min hr0 (lt_min hr1 hr2)
  have hC:0≤C:=hC0.trans (le_max_left _ _)
  refine ⟨r,C,hr,hC,?_⟩
  intro c
  fin_cases c
  · exact hmono 0 r0 C0 r C h0 hr (min_le_left _ _) (le_max_left _ _)
  · exact hmono 1 r1 C1 r C h1 hr
      ((min_le_right r0 (min r1 r2)).trans (min_le_left _ _))
      ((le_max_left C1 C2).trans (le_max_right _ _))
  · exact hmono 2 r2 C2 r C h2 hr
      ((min_le_right r0 (min r1 r2)).trans (min_le_right _ _))
      ((le_max_right C1 C2).trans (le_max_right _ _))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularThreeColorRadius432
