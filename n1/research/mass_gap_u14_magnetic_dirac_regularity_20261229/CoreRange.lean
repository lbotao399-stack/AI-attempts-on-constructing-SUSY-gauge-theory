import Regularity.Distribution

/-!
# The orthogonal complement of the smooth range is exactly the selected four-plane
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory

open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
open XuGap.NativePTransitions947 (Vec)
open XuGap.NativeGridCells947 (unitMeasure)
open Submodule
variable {s : Selection} {X Y U V : CellSpace} {u v : Vec → Fiber}


theorem distribution.add (h : distribution s X Y) (g : distribution s U V) :
    distribution s (X+U) (Y+V) := by
  intro v p
  rw [inner_add_left,inner_add_left,add_add_add_comm,h v p,g v p,add_zero]

theorem distribution.sub (h : distribution s X Y) (g : distribution s U V) :
    distribution s (X-U) (Y-V) := by
  intro v p
  rw [inner_sub_left,inner_sub_left,sub_add_sub_comm,h v p,g v p,sub_zero]

theorem distribution.smul (c : ℂ) (h : distribution s X Y) :
    distribution s (c • X) (c • Y) := by
  intro v p
  rw [inner_smul_left,inner_smul_left,←mul_add,h v p,mul_zero]

def smoothDomain : Submodule ℂ CellSpace where
  carrier := {X | ∃ v, ∃ p : Test v, cellOf p = X}
  zero_mem' := ⟨_,test_zero,cell_zero⟩
  add_mem' := by
    rintro _ _ ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
    exact ⟨_,p.add q,cell_add p q⟩
  smul_mem' := by
    rintro c _ ⟨_,p,rfl⟩
    exact ⟨_,p.smul c,cell_smul p c⟩

def smoothImage (s : Selection) : Submodule ℂ CellSpace where
  carrier := {Y | ∃ X ∈ smoothDomain, distribution s X Y}
  zero_mem' := ⟨_,smoothDomain.zero_mem,distribution_zero.mpr (Submodule.zero_mem _)⟩
  add_mem' := by
    rintro _ _ ⟨_,p,b⟩ ⟨_,q,c⟩
    exact ⟨_,smoothDomain.add_mem p q,b.add c⟩
  smul_mem' := by
    rintro c _ ⟨_,p,b⟩
    exact ⟨_,smoothDomain.smul_mem c p,b.smul c⟩

theorem image_iff : Y ∈ smoothImage s ↔ ∃ v, ∃ p : Test v, cellOf (p.dirac s.ε) = Y := by
  constructor
  · rintro ⟨_,⟨v,p,rfl⟩,h⟩
    exact ⟨v,p,(distribution_of_test s p).single h⟩
  rintro ⟨v,p,rfl⟩
  exact ⟨_,⟨v,p,rfl⟩,distribution_of_test s p⟩

theorem annihilator (s : Selection) : (smoothImage s)ᗮ = continuumSpace s := by
  rw [projection_weak]
  apply Submodule.ext
  intro X
  rw [Submodule.mem_orthogonal']
  constructor
  · exact fun h v p => h _ (image_iff.mpr ⟨v,p,rfl⟩)
  intro h Y t
  obtain ⟨v,p,rfl⟩ := image_iff.mp t
  exact h v p

theorem range_closure (s : Selection) : (smoothImage s).topologicalClosure =
    (continuumSpace s)ᗮ := by
  rw [←Submodule.orthogonal_orthogonal_eq_closure,annihilator]

#print axioms XuGap.MagneticGrid.Regularity.distribution.add
#print axioms XuGap.MagneticGrid.Regularity.distribution.sub
#print axioms XuGap.MagneticGrid.Regularity.distribution.smul
#print axioms XuGap.MagneticGrid.Regularity.smoothDomain
#print axioms XuGap.MagneticGrid.Regularity.smoothImage
#print axioms XuGap.MagneticGrid.Regularity.image_iff
#print axioms XuGap.MagneticGrid.Regularity.annihilator
#print axioms XuGap.MagneticGrid.Regularity.range_closure

end XuGap.MagneticGrid.Regularity
