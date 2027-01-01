import ColumnTwist.Ket

/-! Graph over the filled subspace. The input X only contributes its block with vacant row and occupied column. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable (r : State Q) (X : Mat Q)

def graph : Mat Q :=
  fun j i => if r i then if r j then if j = i then 1 else 0 else X j i else 0

def ket := build r X Finset.univ.toList

theorem ket_graph : rawPair r (ket r X) = graph r X := by
  ext j i
  rw [ket,build_pair r X _ i j (Finset.nodup_toList _),no_replace]
  by_cases a : i = j
  · subst i; cases u : r j <;> simp [graph,gain,u]
  · cases u : r i <;> cases w : r j <;> simp [graph,gain,u,w,Ne.symm a]

theorem graph_top (i : Q) (hi : r i = true) (x : Q → ℂ) :
    (graph r X *ᵥ x) i = x i := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single i]
  · simp [graph,hi]
  · intro j _ e
    simp [graph,hi,e.symm]
  · simp

theorem graph_sq : graph r X * graph r X = graph r X := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  ext j
  apply Finset.sum_congr rfl
  intro k _
  cases h : r k with
  | true => rw [graph_top r X k h]
  | false => simp [graph,h]

theorem graph_range (x : Q → ℂ) :
    x ∈ Set.range (graph r X).mulVec ↔
      ∀ j, r j = false → x j = ∑ i, if r i then X j i * x i else 0 := by
  constructor
  · rintro ⟨v,rfl⟩ j e
    change (∑ i, graph r X j i * v i) = _
    apply Finset.sum_congr rfl
    intro i _
    cases h : r i with
    | false => simp [graph,h]
    | true => rw [graph_top r X i h]; simp [graph,e,h]
  · intro h
    refine ⟨x,?_⟩
    ext j
    cases e : r j with
    | true => exact graph_top r X j e x
    | false =>
      refine Eq.trans ?_ (h j e).symm
      apply Finset.sum_congr rfl
      intro i _
      cases z : r i <;> simp [graph,e,z]

end ColumnTwist

#print axioms ColumnTwist.ket_graph
#print axioms ColumnTwist.graph_top
#print axioms ColumnTwist.graph_sq
#print axioms ColumnTwist.graph_range
