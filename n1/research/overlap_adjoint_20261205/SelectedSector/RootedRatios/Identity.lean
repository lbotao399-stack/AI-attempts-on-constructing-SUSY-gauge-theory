import RootedRatios.Table

/-! Exact decomposition of the absolutely convergent signed partition with an arbitrary set of excluded sites. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open RatioGas (attached)
open IndependentRatios (Separated)
open scoped Classical
variable {I X : Type} [DecidableEq X] (A : I → Finset X) (S : Finset X)
    {u v : Finset I} {i j : I}
variable (D : Finset X) (f b : Finset I → ℂ)

theorem free_sum (h : Summable f) : Summable (free A D f) := by
  apply h.norm.of_norm_bounded
  intro v
  unfold free
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

def row (u : Finset I) :=
  if attached A S u ∧ Disjoint D (u.biUnion A) then
    f u * total A (D ∪ (u.biUnion A ∪ S)) b else 0

theorem identity (read : ∀ i, (A i).Nonempty) (e : Separated A S f b)
    (h : Summable f) (k : Summable b) : HasSum (row A S D f b) (total A D f) := by
  have z : HasSum (array A S D f b) (total A D f) := by
    rw [← (injective A S).hasSum_iff (outside A S D f b read),on_image A S D f b e]
    exact (free_sum A D f h).hasSum
  refine z.prod_fiberwise fun u => ?_
  by_cases p : attached A S u ∧ Disjoint D (u.biUnion A)
  · simp only [array,row,if_pos p]
    exact (free_sum A _ b k).hasSum.mul_left _
  simp only [array,row,if_neg p]
  exact hasSum_zero

theorem unrestricted : total A ∅ f = ∑' u, f u := by simp [total,free]

theorem vacant (read : ∀ i, (A i).Nonempty) (D : Finset X) (full : ∀ x, x ∈ D) :
    total A D f = f ∅ := by
  unfold total
  rw [tsum_eq_single ∅]
  · simp [free]
  intro v hv
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hv
  obtain ⟨x,hx⟩ := read i
  rw [free,if_neg]
  exact fun d => Finset.disjoint_left.mp d (full x) (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.free_sum
#print axioms XuGap.RootedRatios.row
#print axioms XuGap.RootedRatios.identity
#print axioms XuGap.RootedRatios.unrestricted
#print axioms XuGap.RootedRatios.vacant
