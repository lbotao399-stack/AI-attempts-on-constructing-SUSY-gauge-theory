import GthBounds

/-!
# Exact equivalence of the finite growth checks and the two uniform estimates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel
variable {T : Theory} {N : ℕ} {F : Frame freeM T}

theorem growth_of_sizes (a : F.Sizes) : Growth F := by
  refine ⟨a.r_pos,a.top,fun N j => a.up N (onFields F N j),?_⟩
  intro N k j
  let x := basis (freeM.X (N+1)) j
  obtain ⟨l,hl,e⟩ := (onTop F N k).property
  obtain ⟨C,w⟩ := a.down N l ((Submodule.mem_dualAnnihilator l).mp hl)
  refine ⟨C * ‖x‖,fun i => ?_⟩
  change ‖(onTop F N k).val ((F.J (N+1) i).symm x)‖ ≤ _
  rw [← e,mul_right_comm C]
  exact w i x

theorem sizes_of_growth (a : Growth F) : F.Sizes := by
  refine ⟨a.r_pos,a.top,?_,?_⟩
  · intro N V
    exact fixed_growth (onFields F N) (fun i => (F.J N i).toLinearMap) (rateUp F N) (a.up N) V
  intro N l h
  let v : topForms T N :=
    ⟨restrictDual T N l,⟨l,(Submodule.mem_dualAnnihilator l).mpr h,rfl⟩⟩
  let L := fun i => v.val.comp (F.J (N+1) i).symm.toLinearMap
  apply uniform_growth (basis (freeM.X (N+1))) L (rateDown F N)
  intro j
  exact fixed_growth (onTop F N) (topEntry F N (basis (freeM.X (N+1)) j))
    (rateDown F N) (fun k => a.down N k j) v

theorem growth_iff (F : Frame freeM T) : Growth F ↔ F.Sizes :=
  ⟨sizes_of_growth,growth_of_sizes⟩

#print axioms FrameRotation.growth_of_sizes
#print axioms FrameRotation.sizes_of_growth
#print axioms FrameRotation.growth_iff
end FrameRotation
