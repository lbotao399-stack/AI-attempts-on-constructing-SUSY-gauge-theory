import TargetFree.OnlyPairs

/-! Test the first insertion in (31) without permuting the two fields. The transpose acts only on the numerical matrix. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

def firstSlot {R : Type} [Zero R] {f g : Test} (h : Separated f g) (v : R) : Slot R where
  left := []
  f := f
  right := [(v,g)]
  ok := by
    have d : Disjoint (tsupport f) (tsupport g) :=
      Set.disjoint_left.mpr fun x x1 x2 => lt_irrefl _ (h.2.2 x x1 x x2)
    simp [Disjoined,d,h.1,h.2.1]

def frontOnly {R : Type} [Zero R] {f g : Test} (h : Separated f g) : Slot R where
  left := []
  f := f
  right := []
  ok := by simp [Disjoined,h.1]

def firstRows {R : Type} [AddCommGroup R] (W : Word R → ℂ) {F G : Tests}
    (sep : ∀ i j, Separated (F i) (G j)) (v : Labels → R) (i : GroupIndex) :
    profiles W →ₗ[ℂ] (Panel → ℂ) where
  toFun d j := d.val (firstSlot (sep i j.1) (v j.2)) -
    d.val (frontOnly (sep i j.1)) * W [(v j.2,G j.1)]
  map_add' a b := by funext j; simp; ring
  map_smul' z a := by funext j; simp; ring

theorem transpose_corrected (P : Matrix Panel Panel ℂ) (l r a b : Panel → ℂ) :
    (corrected P l r a b)ᵀ = corrected Pᵀ r l b a := by
  ext i j
  simp only [corrected,transpose_apply,of_apply]
  ring

theorem transpose_cross (P : Matrix Panel Panel ℂ) (l r : Panel → ℂ) :
    (cross P l r)ᵀ = cross Pᵀ r l := by
  ext i j
  simp only [cross,transpose_apply,of_apply,mul_comm]

theorem first_block {P : Matrix Panel Panel ℂ} {l r a b : Panel → ℂ}
    (hu : IsUnit (corrected P l r a b)) :
    ∃ i : GroupIndex, Function.Injective (slab (cross P l r)ᵀ i).mulVec := by
  have ht : IsUnit (corrected P l r a b)ᵀ := by
    rw [isUnit_iff_isUnit_det,det_transpose]
    exact (isUnit_iff_isUnit_det _).mp hu
  rw [transpose_corrected] at ht
  obtain ⟨i,_,hi⟩ := a_block ht
  exact ⟨i,by rw [transpose_cross]; exact hi⟩

end
end TargetFree

#print axioms TargetFree.firstSlot
#print axioms TargetFree.frontOnly
#print axioms TargetFree.firstRows
#print axioms TargetFree.transpose_corrected
#print axioms TargetFree.transpose_cross
#print axioms TargetFree.first_block
