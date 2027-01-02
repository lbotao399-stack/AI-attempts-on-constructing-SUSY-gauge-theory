import TargetThinRank.Kernel

/-! Minimize the dimension over finite cuts. No topology on the index set enters. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

theorem detect [FiniteDimensional ℂ E] (F : I → E →L[ℂ] ℂ) :
    ∃ s : Finset I, screen F s = common F := by
  classical
  have h : ∃ n : ℕ, ∃ s : Finset I, Module.finrank ℂ (screen F s) = n :=
    ⟨_,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec h
  refine ⟨s,le_antisymm ?_ (complete_le F s)⟩
  intro x hx
  apply mem_common.mpr
  intro i
  have le : screen F (insert i s) ≤ screen F s := by
    intro y hy
    exact mem_screen.mpr fun j hj => mem_screen.mp hy j (Finset.mem_insert_of_mem hj)
  have eq : screen F (insert i s) = screen F s := by
    apply Submodule.eq_of_le_of_finrank_le le
    rw [hs]
    exact Nat.find_min' h ⟨insert i s,rfl⟩
  exact mem_screen.mp (eq.symm ▸ hx : x ∈ screen F (insert i s)) i (Finset.mem_insert_self ..)

end
end TargetThinRank

#print axioms TargetThinRank.detect
