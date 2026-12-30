import CoreClaim
import OddFaces

/-!
# Covariance of the span of compactly smeared words
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

open Deriv

theorem move_word (h : Translations T) (x : E4) (l : List (T.L × Test))
    (c : ∀ a ∈ l, HasCompactSupport a.2) :
    ∃ m : List (T.L × Test), (∀ a ∈ m, HasCompactSupport a.2) ∧
    T.U.move x ((l.map fun a => T.field a.1 a.2).prod T.Ω) =
      (m.map fun a => T.field a.1 a.2).prod T.Ω := by
  induction l with
  | nil =>
    refine ⟨[],by simp,?_⟩
    exact Subtype.ext (h.vacuum_trans x)
  | cons a l ih =>
    obtain ⟨m,k,e⟩ := ih (fun b i => c b (List.mem_cons_of_mem _ i))
    refine ⟨(a.1, tr x a.2) :: m, ?_, ?_⟩
    · intro b i
      rcases List.mem_cons.mp i with rfl|j
      · exact OddLocal.compact_tr _ (c a (List.mem_cons_self ..)) _
      · exact k b j
    · simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ← e]
      exact Subtype.ext (h.field_trans a.1 x a.2 (tr x a.2) (by intro y; simp) _)

theorem stable (h : Translations T) : Stable T.U T.localVectors := by
  intro v hv x
  change T.U.move x v ∈ T.localVectors
  unfold Theory.localVectors at hv
  induction hv using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    exact Submodule.subset_span (move_word h x l c)
  | zero =>
    have i : T.U.move x 0 = 0 := Subtype.ext (map_zero (T.U.trans x))
    exact i.symm ▸ T.localVectors.zero_mem
  | add a b _ _ i j =>
    rw [Move.move_add]
    exact T.localVectors.add_mem i j
  | smul c a _ i =>
    rw [Move.move_smul]
    exact T.localVectors.smul_mem c i

#print axioms LocalCore.move_word
#print axioms LocalCore.stable
end LocalCore
