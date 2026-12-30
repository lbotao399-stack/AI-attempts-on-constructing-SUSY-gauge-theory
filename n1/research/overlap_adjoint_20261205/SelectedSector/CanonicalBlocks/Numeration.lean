import CanonicalBlocks.Branch

/-! Number surviving slots in each block by the occurrence positions of the entire retained word. Empty blocks keep an empty slot list. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

variable {S I : Type} {n : ℕ} (e : Fin n ↪ S)
open Classical in
def lookup (y : S) :=
  if h : ∃ i, e i = y then [h.choose] else []

theorem lookup_hit (i : Fin n) : lookup e (e i) = [i] := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [lookup,dif_pos h,e.injective h.choose_spec]

def slots (u : List S) := u.flatMap (lookup e)

theorem slots_map (v : List (Fin n)) : slots e (v.map e) = v := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [List.map_cons,slots,List.flatMap_cons,lookup_hit]
    exact congrArg (i :: ·) ih

theorem map_slots (u : List S) (h : ∀ t ∈ u, ∃ i, e i = t) : (slots e u).map e = u := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    obtain ⟨i,rfl⟩ := h t List.mem_cons_self
    rw [slots,List.flatMap_cons,lookup_hit,List.singleton_append,List.map_cons]
    exact congrArg (e i :: ·) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

variable (verts : I → List S) (l : List I)
    (read : (List.finRange n).map e = l.flatMap verts)

include read in
theorem slots_order : l.flatMap (slots e ∘ verts) = List.finRange n := by
  have v := slots_map e (List.finRange n)
  rw [read,slots,List.flatMap_assoc] at v
  exact v

include read in
theorem slots_vertex (i : I) (hi : i ∈ l) : (slots e (verts i)).map e = verts i := by
  apply map_slots
  intro t ht
  have h : t ∈ l.flatMap verts := List.mem_flatMap.mpr ⟨i,hi,ht⟩
  rw [← read] at h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact ⟨j,rfl⟩

include read in
theorem slots_length (i : I) (hi : i ∈ l) :
    (slots e (verts i)).length = (verts i).length := by
  simpa only [List.length_map] using congrArg List.length (slots_vertex e verts l read i hi)

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.lookup
#print axioms XuGap.CanonicalBlocks.lookup_hit
#print axioms XuGap.CanonicalBlocks.slots
#print axioms XuGap.CanonicalBlocks.slots_map
#print axioms XuGap.CanonicalBlocks.map_slots
#print axioms XuGap.CanonicalBlocks.slots_order
#print axioms XuGap.CanonicalBlocks.slots_vertex
#print axioms XuGap.CanonicalBlocks.slots_length
