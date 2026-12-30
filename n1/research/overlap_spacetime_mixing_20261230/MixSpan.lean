import MixLinear

/-!
# Span induction on the two polynomial arguments
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem on_vectors {A : Module.End ℂ T.U.smooth} {w : T.U.smooth}
    (h : ∀ l : List (T.L × Test), CompactWord (T := T) l →
      Cluster T A (word T l T.Ω) w F X) : ∀ v ∈ T.localVectors, Cluster T A v w F X := by
  intro v p
  unfold Theory.localVectors at p
  induction p using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    exact h l c
  | zero =>
    have z := scale_vec 0 (h [] (by intro a ha; simp at ha))
    simpa using z
  | add a b _ _ i j => exact add_vec i j
  | smul c a _ i => exact scale_vec c i

theorem on_operators {v w : T.U.smooth}
    (h : ∀ l : List (T.L × Test), CompactWord (T := T) l →
      Cluster T (word T l) v w F X) : ∀ A ∈ localPoly T, Cluster T A v w F X := by
  intro A p
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    exact h l c
  | zero =>
    have z := scale_op 0 (h [] (by intro a ha; simp at ha))
    simpa using z
  | add a b _ _ i j => exact add_op i j
  | smul c a _ i => exact scale_op c i

#print axioms SpacetimeMixing.on_vectors
#print axioms SpacetimeMixing.on_operators
end SpacetimeMixing
