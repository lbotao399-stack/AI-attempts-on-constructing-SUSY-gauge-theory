import CanonicalBlocks.Carried
import CanonicalBlocks.Numeration

/-! Build the surviving block list itself. The list of its regions is fixed independently of the branch, and every retained physical key keeps its own anchor. -/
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

variable (pre : List (List S × Finset T)) (whereAt : S → T)
    (pe : ∀ z ∈ pre, Even z.1.length)
    (pi : ∀ z ∈ pre, ∀ i ∈ z.1, whereAt i ∈ z.2)
    (link : ∀ t, whereAt (j t) = site t.1)

def located (whereAt : S → T) (v : List (List S × Finset T)) :=
  ∀ z ∈ v, Even z.1.length ∧ ∀ i ∈ z.1, whereAt i ∈ z.2

def footprint :=
  pre.map Prod.snd ++ (positions areas l).map (supportOf (areas ∘ l.get))

include inside even pe pi link in
theorem layout (ht : t ∈ reduce (incident w areas l).flatten) :
    ∃ v : List (List S × Finset T),
      v.flatMap Prod.fst = pre.flatMap Prod.fst ++ t.2.map j ∧
      v.map Prod.snd = footprint areas l pre ∧ located whereAt v := by
  obtain ⟨r,e⟩ := block_parts _ (incident_pairwise w areas l site inside) ht
  refine ⟨pre ++ carried j areas l r,?_,?_,?_⟩
  · rw [List.flatMap_append,carried_word j w areas l e]
  · rw [List.map_append,carried_regions j w areas l e]
    rfl
  · intro z hz
    rcases List.mem_append.mp hz with a | a
    · exact ⟨pe z a,pi z a⟩
    refine ⟨carried_even j w areas l even e z a,fun i hi => ?_⟩
    obtain ⟨b,rfl,h⟩ := carried_support j w areas l site inside e z a i hi
    rwa [link]

omit [DecidableEq T] in
theorem footprint_slots (v : List (List S × Finset T)) (hv : located whereAt v)
    {n : ℕ} (e : Fin n ↪ S) (read : (List.finRange n).map e = v.flatMap Prod.fst) :
    let f := fun i : Fin v.length => slots e (v.get i).1
    (List.finRange v.length).flatMap f = List.finRange n ∧
      (∀ i, Even (f i).length) ∧ ∀ i u, u ∈ f i → whereAt (e u) ∈ (v.get i).2 := by
  intro f
  have rr : (List.finRange n).map e =
      (List.finRange v.length).flatMap (Prod.fst ∘ v.get) := by rw [expand_positions,read]
  have bound (i : Fin v.length) := hv _ (v.get_mem i)
  refine ⟨slots_order e _ _ rr,fun i => ?_,fun i u hu => ?_⟩
  · unfold f
    rw [slots_length e Prod.fst v read _ (v.get_mem i)]
    exact (bound i).1
  · apply (bound i).2
    rw [← slots_vertex e Prod.fst v read _ (v.get_mem i)]
    exact List.mem_map_of_mem hu

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.located
#print axioms XuGap.CanonicalBlocks.footprint
#print axioms XuGap.CanonicalBlocks.layout
#print axioms XuGap.CanonicalBlocks.footprint_slots
