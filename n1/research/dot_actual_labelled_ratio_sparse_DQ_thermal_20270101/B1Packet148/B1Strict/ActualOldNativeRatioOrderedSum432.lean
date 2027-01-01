import ActualOldNativeRatioQuadraticPrice432
import Mathlib.Data.Fin.Tuple.Basic
/-! Exact ordered list enumeration of all native intermediate slots.
For each depth the full finite list sum is the literal matrix product,
with signs and repeated slots unchanged. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualRatioHalfWeightChain851
open scoped BigOperators Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeRatioPositiveOrderedSum432(A E:Matrix G G ℝ)(n:ℕ)(i j:G):
    (∑p:Fin n→G,actualOldNativePositiveRatioChain432 A E i j (List.ofFn p))=(E^n*A) i j:=by
  induction n generalizing i with
  | zero=>
    simp [actualOldNativePositiveRatioChain432,List.ofFn_zero]
  | succ n ih=>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>G))]
    rw [Fintype.sum_prod_type,pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    calc
      _=∑p:Fin n→G,E i x*actualOldNativePositiveRatioChain432 A E x j (List.ofFn p):=by
        apply Finset.sum_congr rfl
        intro p _
        change actualOldNativePositiveRatioChain432 A E i j (List.ofFn (Fin.cons x p))=_
        simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,actualOldNativePositiveRatioChain432]
      _=_:=by rw [←Finset.mul_sum,ih x]
theorem actualOldNativeRatioSignedPositiveChain432(A E:Matrix G G ℝ)(i j:G)(l:List G):
    actualRatioChain A E i j l=actualOldNativePositiveRatioChain432 A (-E) i j l:=by
  induction l generalizing i with
  | nil=>rfl
  | cons x xs ih=>rw [actualRatioChain,actualOldNativePositiveRatioChain432,Matrix.neg_apply,ih]
theorem actualOldNativeRatioOrderedPowerSum432(A E:Matrix G G ℝ)(n:ℕ)(i j:G):
    (∑p:Fin n→G,actualRatioChain A E i j (List.ofFn p))=((-E)^n*A) i j:=by
  simp_rw [actualOldNativeRatioSignedPositiveChain432]
  exact actualOldNativeRatioPositiveOrderedSum432 A (-E) n i j
theorem actualOldNativeRatioHalfChainFullSum432(A E:Matrix G G ℝ)(n:ℕ)(i:G):
    (∑j:G,∑p:Fin n→G,actualOldNativePositiveRatioChain432 A E i j (List.ofFn p))=
      actualHalfChainRows E A n i:=by
  simp_rw [actualOldNativeRatioPositiveOrderedSum432]
  induction n generalizing i with
  | zero=>simp [actualHalfChainRows]
  | succ n ih=>
    rw [pow_succ',Matrix.mul_assoc]
    simp only [Matrix.mul_apply,actualHalfChainRows]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.mul_sum]
    change E i j*(∑x:G,(E^n*A) j x)=_
    rw [ih]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedPowerSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioHalfChainFullSum432
