import D4Bridge.BlockFamily

/-! Maximality exhausts every simple block when the span of selected blocks is invariant. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical
variable {I V : Type} {J : I → Type} [AddCommGroup V] [Module ℂ V]
theorem block_select {b : ∀ i, J i → V} (h : ∀ i, LinearIndependent ℂ (b i))
    (alt : ∀ s i, Submodule.span ℂ (range (b i)) ≤ blockSpan b s ∨
      Disjoint (blockSpan b s) (Submodule.span ℂ (range (b i)))) :
    ∃ s : Set I, LinearIndepOn ℂ (blockVectors b) (blockSlots J s) ∧
      ∀ i, Submodule.span ℂ (range (b i)) ≤ blockSpan b s := by
  obtain ⟨s,hs,hm⟩ := block_maximal b
  refine ⟨s,hs,fun i => ?_⟩
  rcases alt s i with he | hd
  · exact he
  rw [← block_single] at hd
  have hu : LinearIndepOn ℂ (blockVectors b) (blockSlots J (s ∪ {i})) :=
    hs.union (block_independent i (h i)) hd
  have hi : s ∪ {i} ⊆ s := hm hu subset_union_left
  exact block_inclusion b (hi (Or.inr rfl))

def selectedSlot (J : I → Type) (s : Set I) :
    (Σ i : s, J i.val) ≃ blockSlots J s where
  toFun x := ⟨⟨x.1.val,x.2⟩,x.1.property⟩
  invFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
  left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
  right_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl

def blockBasis (b : ∀ i, J i → V) (s : Set I)
    (hs : LinearIndepOn ℂ (blockVectors b) (blockSlots J s)) (h : ⊤ ≤ blockSpan b s) :
    Basis (Σ i : s, J i.val) ℂ V :=
  Basis.mk (v := fun x : Σ i : s, J i.val => b x.1.val x.2)
    ((linearIndependent_equiv (selectedSlot J s)).mpr hs) (by
      apply le_trans h
      apply Submodule.span_mono
      rintro _ ⟨⟨i,j⟩,hi,rfl⟩
      exact ⟨⟨⟨i,hi⟩,j⟩,rfl⟩)

theorem block_basis_apply (b : ∀ i, J i → V) (s : Set I)
    (hs : LinearIndepOn ℂ (blockVectors b) (blockSlots J s)) (h : ⊤ ≤ blockSpan b s)
    (i : s) (j : J i.val) : blockBasis b s hs h ⟨i,j⟩ = b i.val j := by
  rw [blockBasis,Basis.mk_apply]

#print axioms XuGap.NativeSchwartz.block_select
#print axioms XuGap.NativeSchwartz.selectedSlot
#print axioms XuGap.NativeSchwartz.blockBasis
#print axioms XuGap.NativeSchwartz.block_basis_apply
end XuGap.NativeSchwartz
