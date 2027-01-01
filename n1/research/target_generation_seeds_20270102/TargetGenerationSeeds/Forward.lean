import TargetGenerationSeeds.Visible

/-! Push the interior combination and the entire exterior list along a map of labels. Disjointness and the test supports are unchanged. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetBareTransport (words)
open TargetGenerationWords
open scoped SchwartzMap ContDiff
variable {U V : Type} {g : U → V} {D0 : Set Space}
  {B : ℕ → Set U} {f : Test} {u : Word U} {v : Word V}
def image (g : U → V) (B : ℕ → Set U) (k : ℕ) : Set V := g '' B k

def push (g : U → V) (E : SumOf U) : SumOf V :=
  E.map fun t => (t.1,words g t.2)

theorem push_error (g : U → V) (x : U × Test) (E : SumOf U) (u : Word U) :
    push g (error x E u) = error (g x.1,x.2) (push g E) (words g u) := by
  simp only [error,push,List.map_cons,List.map_map,Function.comp_def,TargetBareTransport.append]
  rfl

theorem same_safe (g : U → V) : safe D0 (words g u) ↔ safe D0 u := by
  simp only [safe, Beside,future,TargetBareTransport.disjoined]
  simp only [words,List.forall_mem_map]

theorem same_future (g : U → V) : future (words g u) ↔ future u := by
  simp only [future,TargetBareTransport.disjoined]
  simp only [words,List.forall_mem_map]

theorem send_usable (g : U → V) (h : usable B D0 u) : usable (image g B) D0 (words g u) := by
  refine ⟨(same_safe g).mpr h.1,?_⟩
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (h.2 r hr)
  exact Set.mem_iUnion.mpr ⟨k,r.1,hk,rfl⟩

theorem map_length (g : U → V) (u : Word U) : (words g u).length = u.length := List.length_map _

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.image
#print axioms TargetGenerationSeeds.push
#print axioms TargetGenerationSeeds.push_error
#print axioms TargetGenerationSeeds.same_safe
#print axioms TargetGenerationSeeds.same_future
#print axioms TargetGenerationSeeds.send_usable
#print axioms TargetGenerationSeeds.map_length
