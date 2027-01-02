import Su2Spatial.Independence

/-! A maximal family of disjoint translates controls all centers.
The extra one in the bound also handles the empty patch. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem translate_packing {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]
    (f : I → G × Fin 4) :
    ∃ s : Finset G,
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i j,
        ((f i).1 + a,(f i).2) ≠ ((f j).1 + b,(f j).2)) ∧
      Fintype.card G ≤ s.card * (Fintype.card I * Fintype.card I + 1) := by
  classical
  let P := fun s : Finset G => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i j,
    ((f i).1 + a,(f i).2) ≠ ((f j).1 + b,(f j).2)
  let K := Finset.univ.filter P
  have hn : K.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [P]⟩⟩
  obtain ⟨s,h,hmax⟩ := K.exists_max_image Finset.card hn
  have hs := (Finset.mem_filter.mp h).2
  refine ⟨s,hs,?_⟩
  let g : s × Option (I × I) → G := fun p =>
    match p.2 with
    | none => p.1.val
    | some (i,j) => (f j).1 + p.1.val - (f i).1
  have hg : Function.Surjective g := by
    intro t
    by_cases ht : t ∈ s
    · exact ⟨(⟨t,ht⟩,none),rfl⟩
    by_contra hmiss
    have hsep (b) (hb : b ∈ s) (i j : I) :
        ((f i).1 + t,(f i).2) ≠ ((f j).1 + b,(f j).2) := by
      intro he
      apply hmiss
      refine ⟨(⟨b,hb⟩,some (i,j)),?_⟩
      change (f j).1 + b - (f i).1 = t
      rw [← show (f i).1 + t = (f j).1 + b from congrArg Prod.fst he,add_sub_cancel_left]
    have hin : P (insert t s) := by
      intro a ha b hb hab i j
      rcases Finset.mem_insert.mp ha with rfl | ha₀ <;>
        rcases Finset.mem_insert.mp hb with rfl | hb₀
      · exact (hab rfl).elim
      · exact hsep b hb₀ i j
      · exact Ne.symm (hsep a ha₀ j i)
      · exact hs a ha₀ b hb₀ hab i j
    have hh := hmax (insert t s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hin⟩)
    rw [Finset.card_insert_of_not_mem ht] at hh
    omega
  simpa only [Fintype.card_prod,Fintype.card_option,Fintype.card_coe] using
    Fintype.card_le_of_surjective g hg

end Thermal.Su2Construction
end
