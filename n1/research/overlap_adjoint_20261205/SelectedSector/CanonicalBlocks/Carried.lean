import CanonicalBlocks.Incident
import CanonicalBlocks.Blockwise

/-! Carry the full incoming support of each connected block through the reduction, including the branch of degree zero. Index overlaps by actual positions. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
variable {F S : Type} [DecidableEq F] (j : F × Bool ↪ S)

variable {I T : Type} (w : I → List (F × Bool)) (areas : I → Finset T)
    (l : List I) (site : F → T)
    (inside : ∀ i ∈ l, ∀ t ∈ w i, site t.1 ∈ areas i)
    (even : ∀ i ∈ l, Even (w i).length)

variable [DecidableEq T] {t : ℂ × List (F × Bool)} {parts : series F}
    (ok : components (incident w areas l) t parts)

def carried (parts : series F) : List (List S × Finset T) :=
  ((positions areas l).zip parts).map fun z =>
    (z.2.2.map j, supportOf (areas ∘ l.get) z.1)

omit [DecidableEq T] in
include ok in
theorem matched :
    List.Forall₂ (fun u r => r ∈ reduce (u.flatMap (w ∘ l.get)))
      (positions areas l) parts := by
  exact (List.forall₂_map_left_iff (f := fun u : List (Fin l.length) => u.flatMap (w ∘ l.get))
    (R := fun u r => r ∈ reduce u)).mp ok.1

include ok in
theorem carried_word :
    (carried j areas l parts).flatMap Prod.fst = t.2.map j := by
  have len := (matched w areas l ok).length_eq
  have e := List.map_snd_zip len.ge
  rw [carried,List.flatMap_map,ok.2.2,List.map_flatMap]
  conv => rhs; rw [← e,List.flatMap_map]

include ok in
theorem carried_regions :
    (carried j areas l parts).map Prod.snd =
      (positions areas l).map (supportOf (areas ∘ l.get)) := by
  have e := List.map_fst_zip (matched w areas l ok).length_eq.le
  rw [carried,List.map_map]
  conv => rhs; rw [← e,List.map_map]
  rfl

include ok even in
theorem carried_even (z : List S × Finset T) (hz : z ∈ carried j areas l parts) :
    Even z.1.length := by
  obtain ⟨⟨g,r⟩,h,rfl⟩ := List.mem_map.mp hz
  have hk := (List.forall₂_iff_zip.mp (matched w areas l ok)).2 h
  have link : g ∈ positions areas l := by
    have e := List.map_fst_zip (matched w areas l ok).length_eq.le
    exact e ▸ (show g ∈ ((positions areas l).zip parts).map Prod.fst from List.mem_map_of_mem h)
  have he := incident_even w areas l even _ (List.mem_map_of_mem link)
  simpa only [List.length_map] using reduce_even _ he hk

include ok inside in
theorem carried_support (z : List S × Finset T) (hz : z ∈ carried j areas l parts) :
    ∀ i ∈ z.1, ∃ r, j r = i ∧ site r.1 ∈ z.2 := by
  obtain ⟨⟨g,r⟩,h,rfl⟩ := List.mem_map.mp hz
  have hk := (List.forall₂_iff_zip.mp (matched w areas l ok)).2 h
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  obtain ⟨k,hk',hf⟩ := List.mem_flatMap.mp ((retained _ _ hk).1 hv)
  exact ⟨v,rfl,(support_iff _ _ _).mpr ⟨k,hk',inside _ (l.get_mem k) v hf⟩⟩

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.carried
#print axioms XuGap.CanonicalBlocks.matched
#print axioms XuGap.CanonicalBlocks.carried_word
#print axioms XuGap.CanonicalBlocks.carried_regions
#print axioms XuGap.CanonicalBlocks.carried_even
#print axioms XuGap.CanonicalBlocks.carried_support
