import Mathlib.Data.List.Nodup
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Embedding.Basic
namespace OriginalActualThreeListArgumentMatrices948
abbrev SignedSlot (f : Type*) := Sum f f
abbrev ActualSlots (f : Type*) := Sum f (Sum (SignedSlot f) (SignedSlot f))
end OriginalActualThreeListArgumentMatrices948
namespace Step17Source.Occupied.Marked
def threeListKey {f : Type*} (raw : List f)
    (incoming comparison : List (f⊕f)) :
    List (OriginalActualThreeListArgumentMatrices948.ActualSlots f) :=
  raw.map Sum.inl ++ incoming.map (Sum.inr∘Sum.inl) ++ comparison.map (Sum.inr∘Sum.inr)

theorem threeListKey_distinct {f : Type*} (raw : List f)
    (incoming comparison : List (f⊕f))
    (hr:raw.Nodup) (hi:incoming.Nodup) (hc:comparison.Nodup) :
    (threeListKey raw incoming comparison).Nodup := by
  unfold threeListKey
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨hr.map Sum.inl_injective, hi.map (Sum.inr_injective.comp Sum.inl_injective), ?_⟩, hc.map (Sum.inr_injective.comp Sum.inr_injective), ?_⟩
  · intro a ha b hb; simp only [List.mem_map] at ha hb; rcases ha with ⟨x, _, rfl⟩; rcases hb with ⟨y, _, rfl⟩; simp
  · intro a ha b hb; simp only [List.mem_append, List.mem_map] at ha hb; rcases hb with ⟨y, _, rfl⟩; rcases ha with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> simp

/-- Ordered key on the original three disjoint lists, not a reconstruction
of the separately absent actualThreeListBranchKey constructor. -/
def actualThreeListKeyEmbedding432 {f : Type*} (raw : List f)
    (incoming comparison : List (f⊕f)) (hr : raw.Nodup)
    (hi : incoming.Nodup) (hc : comparison.Nodup) :
    Fin (threeListKey raw incoming comparison).length ↪
      OriginalActualThreeListArgumentMatrices948.ActualSlots f :=
  ⟨(threeListKey raw incoming comparison).get,
    (threeListKey_distinct raw incoming comparison hr hi hc).injective_get⟩

theorem actualThreeListKeyEmbedding432_apply {f : Type*} (raw : List f)
    (incoming comparison : List (f⊕f)) (hr : raw.Nodup)
    (hi : incoming.Nodup) (hc : comparison.Nodup)
    (i : Fin (threeListKey raw incoming comparison).length) :
    actualThreeListKeyEmbedding432 raw incoming comparison hr hi hc i =
      (threeListKey raw incoming comparison).get i := rfl

theorem threeListKey_length432 {f : Type*} (raw : List f)
    (incoming comparison : List (f⊕f)) :
    (threeListKey raw incoming comparison).length =
      raw.length + incoming.length + comparison.length := by
  simp [threeListKey, Nat.add_assoc]

#print axioms actualThreeListKeyEmbedding432
#print axioms actualThreeListKeyEmbedding432_apply
#print axioms threeListKey_length432
end Step17Source.Occupied.Marked
