import GroupedPaths.PathEntry

/-! Concatenating two complete path series uses the Cartesian product of their occurrence sets and adds the recorded lengths. The two evaluated factors always see the same field. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

variable {Ω : Type} {α : ℝ} (A B : Entry Ω α)

def Entry.concat : Entry Ω α where
  Path := A.Path × B.Path
  value x p := A.value x p.1 * B.value x p.2
  length p := A.length p.1 + B.length p.2
  bound p := A.bound p.1 * B.bound p.2
  len p := add_nonneg (A.len _) (B.len _)
  nn p := mul_nonneg (A.nn _) (B.nn _)
  controls x p := by
    rw [norm_mul]
    exact mul_le_mul (A.controls x _) (B.controls x _) (norm_nonneg _) (A.nn _)
  finite := by
    have s := A.finite.mul_of_nonneg B.finite A.weight_nn B.weight_nn
    refine s.congr (fun p => ?_)
    rw [mul_add, Real.exp_add]
    ring

theorem Entry.concat_weight (p : A.Path × B.Path) :
    (A.concat B).weight p = A.weight p.1 * B.weight p.2 := by
  dsimp [Entry.concat, Entry.weight]
  rw [mul_add, Real.exp_add]
  ring

theorem Entry.concat_total : (A.concat B).total = A.total * B.total := by
  have s : Summable (fun p : A.Path × B.Path => A.weight p.1 * B.weight p.2) :=
    A.finite.mul_of_nonneg B.finite A.weight_nn B.weight_nn
  have e : (A.concat B).total = ∑' p : A.Path × B.Path, A.weight p.1 * B.weight p.2 :=
    tsum_congr (fun p => A.concat_weight B p)
  rw [e, s.tsum_prod]
  have sA : Summable A.weight := A.finite
  have sB : Summable B.weight := B.finite
  simp_rw [fun p => sB.tsum_mul_left (A.weight p)]
  exact sA.tsum_mul_right _

theorem Entry.concat_read (ha : 0 ≤ α) (x : Ω) :
    (A.concat B).read x = A.read x * B.read x :=
  (tsum_mul_tsum_of_summable_norm (A.summable ha x).norm (B.summable ha x).norm).symm

def Entry.combine : Entry Ω α where
  Path := A.Path ⊕ B.Path
  value x := Sum.elim (A.value x) (B.value x)
  length := Sum.elim A.length B.length
  bound := Sum.elim A.bound B.bound
  len := fun p => by cases p with
    | inl q => exact A.len q
    | inr q => exact B.len q
  nn := fun p => by cases p with
    | inl q => exact A.nn q
    | inr q => exact B.nn q
  controls x p := by cases p with
    | inl q => exact A.controls x q
    | inr q => exact B.controls x q
  finite := by
    apply Summable.sum
    · exact A.finite
    · exact B.finite

theorem Entry.combine_total : (A.combine B).total = A.total + B.total := by
  exact Summable.tsum_sum (f := fun p : A.Path ⊕ B.Path => (A.combine B).weight p)
    A.finite B.finite

theorem Entry.combine_read (ha : 0 ≤ α) (x : Ω) :
    (A.combine B).read x = A.read x + B.read x := by
  exact Summable.tsum_sum (f := fun p : A.Path ⊕ B.Path => (A.combine B).value x p)
    (A.summable ha x) (B.summable ha x)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Entry.concat
#print axioms XuGap.GroupedPaths.Entry.concat_weight
#print axioms XuGap.GroupedPaths.Entry.concat_total
#print axioms XuGap.GroupedPaths.Entry.concat_read
#print axioms XuGap.GroupedPaths.Entry.combine
#print axioms XuGap.GroupedPaths.Entry.combine_total
#print axioms XuGap.GroupedPaths.Entry.combine_read
