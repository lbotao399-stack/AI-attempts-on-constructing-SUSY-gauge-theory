import CanonicalBlocks.Induced
import CanonicalBlocks.RawComponents

/-! Take the actual occurrences as the vertex type. Every shared physical mode joins the incident regions even if both letters disappear later. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

variable {I T : Type} (w : I → List (F × Bool)) (areas : I → Finset T)
    (l : List I) (site : F → T)
    (inside : ∀ i ∈ l, ∀ t ∈ w i, site t.1 ∈ areas i)
    (even : ∀ i ∈ l, Even (w i).length)

def incident := (positions areas l).map (fun u => u.flatMap (w ∘ l.get))

theorem flat_flat {A B : Type} (v : List (List A)) (f : A → List B) :
    (v.map (fun t => t.flatMap f)).flatten = v.flatten.flatMap f := by
  induction v with
  | nil => rfl
  | cons u v ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.flatMap_append,ih]

omit [DecidableEq F] in
include inside in
theorem incident_apart (i z : Fin l.length)
    (ne : component (areas ∘ l.get) i ≠ component (areas ∘ l.get) z) :
    apart ((w ∘ l.get) i) ((w ∘ l.get) z) := by
  intro a ha b hb eq
  have right := inside _ (l.get_mem z) b hb
  rw [← eq] at right
  exact Finset.disjoint_left.mp (apart_components _ i z ne)
    (inside _ (l.get_mem i) a ha) right

omit [DecidableEq F] in
include inside in
theorem incident_pairwise : (incident w areas l).Pairwise apart := by
  classical
  exact disjoint_components (w ∘ l.get) (component (areas ∘ l.get))
    (incident_apart w areas l site inside) (List.finRange l.length) _ (List.nodup_dedup _)

omit [DecidableEq F] in
include even in
theorem incident_even : ∀ u ∈ incident w areas l, Even u.length := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  clear ht hu
  induction t with
  | nil => exact Even.zero
  | cons i t ih =>
    rw [List.flatMap_cons,List.length_append]
    exact (even _ (l.get_mem i)).add ih

include K inside even in
theorem incident_order :
    (positions areas l).flatten.Perm (List.finRange l.length) ∧
    rawOps c j (l.flatMap w) = rawOps c j (incident w areas l).flatten := by
  classical
  have e := raw_components K (w ∘ l.get) (fun i => even _ (l.get_mem i))
    (component (areas ∘ l.get)) (incident_apart w areas l site inside)
    (List.finRange l.length) _ (List.nodup_dedup _) (fun _ h => List.mem_dedup.mpr
      (List.mem_map_of_mem h))
  rw [incident,flat_flat,← expand_positions w l]
  exact e

include K inside even in
theorem incident_perm : (incident w areas l).flatten.Perm (l.flatMap w) := by
  have perm := (incident_order K w areas l site inside even).1
  rw [incident,flat_flat,← expand_positions w l]
  exact perm.flatMap_right _

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.incident
#print axioms XuGap.CanonicalBlocks.flat_flat
#print axioms XuGap.CanonicalBlocks.incident_apart
#print axioms XuGap.CanonicalBlocks.incident_pairwise
#print axioms XuGap.CanonicalBlocks.incident_even
#print axioms XuGap.CanonicalBlocks.incident_order
#print axioms XuGap.CanonicalBlocks.incident_perm
