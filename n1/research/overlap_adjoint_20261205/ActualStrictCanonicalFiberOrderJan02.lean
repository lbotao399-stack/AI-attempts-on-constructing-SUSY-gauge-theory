import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Finset.Basic

namespace ActualStrictCanonicalFiberOrderJan02
variable {F : Type} [LinearOrder F]
theorem sortFilter (A:Finset F)(p:F→Bool):
    (A.filter (p ·)).sort (·≤·)=(A.sort (·≤·)).filter p:=by
  have h:=List.toFinset_sort (r:=(·≤·))
    (l:=(A.sort (·≤·)).filter p) ((Finset.sort_nodup A _).filter p)
  have hs:((A.sort (·≤·)).filter p).Pairwise (·≤·):=
    (Finset.pairwise_sort A _).filter p
  have hh:=h.mpr hs
  simpa using hh

-- The actual original old no-raw three-list key retains these
-- two tags, with the canonical signed bases sorted separately.
def word(A C:Finset F):List (Sum F F):=
  (A.sort (·≤·)).map Sum.inl ++ (C.sort (·≤·)).map Sum.inr

def keepTag(p q:F→Bool):Sum F F→Bool
  | .inl x=>p x
  | .inr x=>q x

theorem wordFilter(A C:Finset F)(p q:F→Bool):
    word (A.filter (p ·)) (C.filter (q ·))=
      (word A C).filter (keepTag p q):=by
  simp [word,sortFilter,List.filter_append,List.filter_map,keepTag,Function.comp_def]

theorem wordNodup(A C:Finset F):(word A C).Nodup:=by
  unfold word
  rw [List.nodup_append]
  refine ⟨(Finset.sort_nodup A _).map Sum.inl_injective,
    (Finset.sort_nodup C _).map Sum.inr_injective,?_⟩
  intro a ha b hb
  rcases List.mem_map.mp ha with ⟨i,hi,rfl⟩
  rcases List.mem_map.mp hb with ⟨j,hj,rfl⟩
  simp

theorem localWordOrderEmbedding(A C:Finset F)(p q:F→Bool):
    ∃ e:Fin (word (A.filter (p ·)) (C.filter (q ·))).length ↪o Fin (word A C).length,
      ∀i,(word (A.filter (p ·)) (C.filter (q ·))).get i=(word A C).get (e i):=by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
  rw [wordFilter]
  exact List.filter_sublist

/-- Any inverse of the canonical physical original key at the
local tagged slots is the order-preserving embedding, because
the literal original key's list is injective. -/
theorem localPhysicalInverseStrictMono(A C:Finset F)(p q:F→Bool)
    (e:Fin (word (A.filter (p ·)) (C.filter (q ·))).length→Fin (word A C).length)
    (h:∀i,(word A C).get (e i)=(word (A.filter (p ·)) (C.filter (q ·))).get i):
    StrictMono e:=by
  obtain ⟨f,hf⟩:=localWordOrderEmbedding A C p q
  have he:∀i,e i=f i:=fun i=>(wordNodup A C).injective_get ((h i).trans (hf i))
  intro i j hij
  rw [he i,he j]
  exact f.strictMono hij
end ActualStrictCanonicalFiberOrderJan02
#print axioms ActualStrictCanonicalFiberOrderJan02.sortFilter
#print axioms ActualStrictCanonicalFiberOrderJan02.wordFilter
#print axioms ActualStrictCanonicalFiberOrderJan02.wordNodup
#print axioms ActualStrictCanonicalFiberOrderJan02.localWordOrderEmbedding
#print axioms ActualStrictCanonicalFiberOrderJan02.localPhysicalInverseStrictMono
