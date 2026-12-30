import RimLimit
import RimMass
import RealEnd

/-!
# After removing the vacuum every vector obeys the strict endpoint limit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem fading : Fading := by
  intro T s e he best x ν law orth
  haveI := law.1
  have a := (Realization.full.2.1 s e he best ν).mp ⟨x,law⟩
  have z := (pin s law Realization.full.1.1).mpr orth
  have y : ν (Iic e \ {0}) = 0 := by
    apply a.2 _ (measurableSet_Iic.diff (measurableSet_singleton _))
    · exact fun h => h.2 rfl
    · rw [show (Iic e \ {0}) ∩ Ioi e = ∅ from
        subset_empty_iff.mp (fun x h => (not_lt.mpr (show x ≤ e from h.1.1) (show e < x from h.2)).elim),measure_empty]
  apply fade
  rw [ae_iff]
  apply measure_mono_null _ (measure_union_null y z)
  intro u hu
  by_cases hz : u = 0
  · exact Or.inr hz
  · exact Or.inl ⟨le_of_not_gt hu,hz⟩

#print axioms GoT.SlowEdge.fading
end GoT.SlowEdge
