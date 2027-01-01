import IndependentRatios.Actual

/-! The part reachable from the marked sites is determined by the chosen labels. Unselected labels are excluded from every path. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open RatioGas (attached)
open IndependentRatios (Separated)
open scoped Classical
variable {I X : Type} [DecidableEq X] (A : I → Finset X) (S : Finset X)
    {u v : Finset I} {i j : I}

def reaches (v : Finset I) (i : I) : Prop :=
  ∀ P : I → Prop, (∀ i ∈ v, ¬Disjoint (A i) S → P i) →
    (∀ i ∈ v, ∀ j ∈ v, ¬Disjoint (A i) (A j) → P i → P j) → P i

def part (v : Finset I) : Finset I := v.filter (reaches A S v)

omit [DecidableEq X] in
theorem mem : i ∈ part A S v ↔ i ∈ v ∧ reaches A S v i := Finset.mem_filter

omit [DecidableEq X] in
theorem subset : part A S v ⊆ v := Finset.filter_subset _ _

omit [DecidableEq X] in
theorem start (hi : i ∈ v) (e : ¬Disjoint (A i) S) : reaches A S v i :=
  fun _ h _ => h i hi e

omit [DecidableEq X] in
theorem move (hi : i ∈ v) (hj : j ∈ v) (e : ¬Disjoint (A i) (A j))
    (a : reaches A S v i) : reaches A S v j :=
  fun P h k => k i hi j hj e (a P h k)

omit [DecidableEq X] in
theorem anchored (v : Finset I) : attached A S (part A S v) := by
  intro P h k i hi
  have w := (mem A S).mp hi
  have e : reaches A S v i ∧ P i := by
    apply w.2 (fun j => reaches A S v j ∧ P j)
    · intro j hj a
      have b := start A S hj a
      exact ⟨b,h j ((mem A S).mpr ⟨hj,b⟩) a⟩
    intro j hj l hl a b
    have c := move A S hj hl a b.1
    exact ⟨c,k _ ((mem A S).mpr ⟨hj,b.1⟩) _ ((mem A S).mpr ⟨hl,c⟩) a b.2⟩
  exact e.2

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.reaches
#print axioms XuGap.RootedRatios.part
#print axioms XuGap.RootedRatios.mem
#print axioms XuGap.RootedRatios.subset
#print axioms XuGap.RootedRatios.start
#print axioms XuGap.RootedRatios.move
#print axioms XuGap.RootedRatios.anchored
