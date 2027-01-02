import ActualOldNativeRatioOccurrenceCore432
/-! Literal original ordered chain nonzero implies every exact
consecutive physical pair lies in the corresponding numerical
E or terminal A support. Repeated labels remain in the ordered
list; no connected-support or formula-read theorem is assumed. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {G:Type}
def actualOldNativeRatioOrderedPairOK432(d:G→G→ℝ)(RE RA:ℝ)(i j:G):List G→Prop
  | []=>d i j≤RA
  | x::xs=>d i x≤RE∧actualOldNativeRatioOrderedPairOK432 d RE RA x j xs
variable [Fintype G][DecidableEq G]
theorem actualOldNativeRatioNonzeroOrderedPairs432(A E:Matrix G G ℝ)(d:G→G→ℝ)(RE RA:ℝ)
    (hA:∀i j,RA<d i j→A i j=0)(hE:∀i j,RE<d i j→E i j=0)
    (i j:G)(l:List G)(h:actualRatioChain A E i j l≠0):
    actualOldNativeRatioOrderedPairOK432 d RE RA i j l:=by
  induction l generalizing i with
  | nil=>
    change d i j≤RA
    apply le_of_not_gt
    intro hn
    exact h (hA i j hn)
  | cons x xs ih=>
    change d i x≤RE∧actualOldNativeRatioOrderedPairOK432 d RE RA x j xs
    have hnE:E i x≠0:=by
      intro hz
      apply h
      rw [actualRatioChain,hz,neg_zero,zero_mul]
    have hnT:actualRatioChain A E x j xs≠0:=by
      intro hz
      apply h
      rw [actualRatioChain,hz,mul_zero]
    exact ⟨le_of_not_gt (fun hn=>hnE (hE i x hn)),ih x hnT⟩
theorem actualOldNativeRatioOrderedEndpointRadius432(d:G→G→ℝ)(RE RA:ℝ)
    (htri:∀i j k,d i j≤d i k+d k j)(i j:G)(l:List G)
    (h:actualOldNativeRatioOrderedPairOK432 d RE RA i j l):
    d i j≤(l.length:ℝ)*RE+RA:=by
  induction l generalizing i with
  | nil=>simpa [actualOldNativeRatioOrderedPairOK432] using h
  | cons x xs ih=>
    change d i x≤RE∧actualOldNativeRatioOrderedPairOK432 d RE RA x j xs at h
    calc
      _≤d i x+d x j:=htri i j x
      _≤RE+((xs.length:ℝ)*RE+RA):=add_le_add h.1 (ih x h.2)
      _=_:=by simp [Nat.cast_add];ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioNonzeroOrderedPairs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedEndpointRadius432
