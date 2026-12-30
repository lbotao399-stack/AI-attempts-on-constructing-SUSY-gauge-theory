import MixLocal

/-!
# Compact insertions preserve the span of local vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open SpacetimeMixing

theorem insert_field (V : T.L) {f : Test} (p : HasCompactSupport f)
    {v : T.U.smooth} (q : v ∈ T.localVectors) : T.field V f v ∈ T.localVectors := by
  unfold Theory.localVectors at q
  induction q using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    refine Submodule.subset_span ⟨(V,f) :: l,?_,rfl⟩
    intro t i
    rcases List.mem_cons.mp i with rfl|i
    · exact p
    · exact c t i
  | zero => rw [map_zero]; exact T.localVectors.zero_mem
  | add a b _ _ i j => rw [map_add]; exact T.localVectors.add_mem i j
  | smul c a _ i => rw [map_smul]; exact T.localVectors.smul_mem c i

theorem insert_word {l : List (T.L × Test)} (p : CompactWord (T := T) l)
    {v : T.U.smooth} (q : v ∈ T.localVectors) : word T l v ∈ T.localVectors := by
  induction l with
  | nil => exact q
  | cons a l ih =>
    exact insert_field a.1 (p a (List.mem_cons_self ..))
      (ih (fun t h => p t (List.mem_cons_of_mem _ h)))

#print axioms LocalCommutant.insert_field
#print axioms LocalCommutant.insert_word
end LocalCommutant
