import RootedRatios.Reach

/-! An exact parametrization of each finite selection by its attached part and its full complementary selection. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open RatioGas (attached)
open IndependentRatios (Separated)
open scoped Classical
variable {I X : Type} [DecidableEq X] (A : I → Finset X) (S : Finset X)
    {u v : Finset I} {i j : I}

def split (v : Finset I) := (part A S v, v \ part A S v)

omit [DecidableEq X] in
theorem join (v : Finset I) : (split A S v).1 ∪ (split A S v).2 = v :=
  Finset.union_sdiff_of_subset (subset A S)

omit [DecidableEq X] in
theorem injective : Function.Injective (split A S) :=
  Function.LeftInverse.injective (g:=fun p : Finset I × Finset I => p.1 ∪ p.2) (join A S)

theorem separated (v : Finset I) :
    Disjoint ((part A S v).biUnion A ∪ S) ((v \ part A S v).biUnion A) := by
  rw [Finset.disjoint_biUnion_right]
  intro j hj
  obtain ⟨h,g⟩ := Finset.mem_sdiff.mp hj
  have x : ¬reaches A S v j := fun b => g ((mem A S).mpr ⟨h,b⟩)
  rw [Finset.disjoint_union_left,Finset.disjoint_biUnion_left]
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨l,k⟩ := (mem A S).mp hi
    by_contra e
    exact x (move A S l h e k)
  by_contra e
  exact x (start A S h fun t => e t.symm)

theorem first (a : attached A S u) (d : Disjoint (u.biUnion A ∪ S) (v.biUnion A)) :
    part A S (u ∪ v) = u := by
  apply Finset.Subset.antisymm
  · intro i hi
    apply ((mem A S).mp hi).2 (fun x => x ∈ u)
    · intro j hj h
      apply (Finset.mem_union.mp hj).resolve_right
      intro e
      exact h (Disjoint.mono_left (Finset.subset_biUnion_of_mem A e)
        (Finset.disjoint_union_left.mp d).2.symm)
    intro j _ k hk h t
    apply (Finset.mem_union.mp hk).resolve_right
    intro e
    exact h (Disjoint.mono (Finset.subset_biUnion_of_mem A t) (Finset.subset_biUnion_of_mem A e)
      (Finset.disjoint_union_left.mp d).1)
  intro i hi
  refine (mem A S).mpr ⟨Finset.mem_union_left _ hi,?_⟩
  intro P h e
  exact a P (fun j hj => h j (Finset.mem_union_left _ hj))
    (fun j hj k hk => e j (Finset.mem_union_left _ hj) k (Finset.mem_union_left _ hk)) i hi

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.split
#print axioms XuGap.RootedRatios.join
#print axioms XuGap.RootedRatios.injective
#print axioms XuGap.RootedRatios.separated
#print axioms XuGap.RootedRatios.first
