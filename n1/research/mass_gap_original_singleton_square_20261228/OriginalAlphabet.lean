import XuGap.OriginalSquare

/-!
# Listing each actual U01 coordinate exactly once
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ}

def physicalPairSlots (x : OriginalLine n) : List (Slot n) :=
  [originalLineSlot n (x,0),originalLineSlot n (x,1)]

def physicalAlphabet (n : ℕ) : List (Slot n) :=
  (Finset.univ : Finset (OriginalLine n)).toList.flatMap physicalPairSlots

theorem physicalAlphabet_mem (i : Slot n) : i ∈ physicalAlphabet n := by
  obtain ⟨⟨x,a⟩,rfl⟩ := (originalLineSlot n).surjective i
  refine List.mem_flatMap.mpr ⟨x,by simp,?_⟩
  fin_cases a <;> simp [physicalPairSlots]

theorem physicalAlphabet_nodup (n : ℕ) : (physicalAlphabet n).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    simp [physicalPairSlots]
  apply (Finset.nodup_toList (Finset.univ : Finset (OriginalLine n))).pairwise_of_forall_ne
  intro x _ y _ h
  change List.Disjoint (physicalPairSlots x) (physicalPairSlots y)
  intro i hi hj
  simp only [physicalPairSlots,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl <;> simp [h] at hj

theorem physicalAlphabet_length (n : ℕ) : (physicalAlphabet n).length = slotCount n := by
  have h : (physicalAlphabet n).toFinset = Finset.univ := by
    ext i
    simp [physicalAlphabet_mem]
  rw [← List.toFinset_card_of_nodup (physicalAlphabet_nodup n),h,Finset.card_univ,
    Fintype.card_congr (slotOrder n),Fintype.card_fin]

def basisRow (i : Slot n) : Slot n → ℂ := Pi.single i 1

theorem physicalAlphabet_map {Y Z : Type*} (f : Y → Z) (l : List Y) :
    (l.map f).sublists' = l.sublists'.map (List.map f) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,List.sublists'_cons,List.sublists'_cons,ih,List.map_append,
      List.map_map,List.map_map]
    rfl

end XuGap

#print axioms XuGap.physicalAlphabet_mem
#print axioms XuGap.physicalAlphabet_nodup
#print axioms XuGap.physicalAlphabet_length
#print axioms XuGap.physicalAlphabet_map
