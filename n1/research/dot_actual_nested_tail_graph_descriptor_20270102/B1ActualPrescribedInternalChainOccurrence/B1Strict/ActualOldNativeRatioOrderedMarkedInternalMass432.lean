import ActualOldNativeRatioOrderedSum432
import ActualOldNativeRatioNeumannPartial432
/-! Exact ordered internal-hit price in the original ratio chain.
The prefix and suffix retain the same fixed physical hit slot p.
Each side is summed with actual column/row capacities; no independent
pairing of repeated slots, no extra factor depending on period. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualRowColQuadratic851 XuGap.ActualRatioHalfWeightChain851
open scoped BigOperators Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeRatioChainSplit432(A E:Matrix G G ℝ)(i j p:G)(u v:List G):
    actualOldNativePositiveRatioChain432 A E i j (u++p::v)=
      actualOldNativePositiveRatioChain432 E E i p u*actualOldNativePositiveRatioChain432 A E p j v:=by
  induction u generalizing i with
  | nil=>rfl
  | cons x u ih=>
    simp only [List.cons_append,actualOldNativePositiveRatioChain432,ih]
    ring
theorem actualOldNativeRatioPowerColCap432(T:Matrix G G ℝ)(δ:ℝ)(hδ:0≤δ)(hT:colCap T δ)(n:ℕ):
    colCap (T^n) (δ^n):=by
  induction n with
  | zero=>
    intro j
    simp only [pow_zero,Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  | succ n ih=>
    rw [pow_succ,pow_succ]
    exact actualAbsColMul _ _ _ _ (by positivity) hδ ih hT
theorem actualOldNativeRatioOrderedInternalMass432(A E:Matrix G G ℝ)(δ a:ℝ)
    (hδ:0≤δ)(ha:0≤a)(hA0:∀i j,0≤A i j)(hE0:∀i j,0≤E i j)
    (hEr:rowCap E δ)(hEc:colCap E δ)(hAr:rowCap A a)
    (k l:ℕ)(p:G):
    (∑i:G,∑u:Fin k→G,∑j:G,∑v:Fin l→G,
      actualOldNativePositiveRatioChain432 A E i j (List.ofFn u++p::List.ofFn v))≤δ^(k+1+l)*a:=by
  let pref:=fun (i:G)(u:Fin k→G)=>actualOldNativePositiveRatioChain432 E E i p (List.ofFn u)
  let suff:=fun (j:G)(v:Fin l→G)=>actualOldNativePositiveRatioChain432 A E p j (List.ofFn v)
  have hp0(i:G)(u:Fin k→G):0≤pref i u:=actualOldNativePositiveRatioChainNonneg432 E E hE0 hE0 i p _
  have hs0(j:G)(v:Fin l→G):0≤suff j v:=actualOldNativePositiveRatioChainNonneg432 A E hA0 hE0 p j _
  have hPrefix:∑i:G,∑u:Fin k→G,pref i u≤δ^(k+1):=by
    have hc:=actualOldNativeRatioPowerColCap432 E δ hδ hEc (k+1) p
    simp only [pref,actualOldNativeRatioPositiveOrderedSum432,←pow_succ]
    exact (Finset.sum_le_sum (fun i _=>le_abs_self ((E^(k+1)) i p))).trans hc
  have hSuffix:∑j:G,∑v:Fin l→G,suff j v≤δ^l*a:=by
    have hr:=actualAbsRowMul (E^l) A (δ^l) a (by positivity) ha
      (actualOldNativeRatioPowerRowCap432 E δ hδ hEr l) hAr p
    simp only [suff,actualOldNativeRatioPositiveOrderedSum432]
    exact (Finset.sum_le_sum (fun j _=>le_abs_self ((E^l*A) p j))).trans hr
  simp_rw [actualOldNativeRatioChainSplit432]
  change ∑i:G,∑u:Fin k→G,∑j:G,∑v:Fin l→G,pref i u*suff j v≤_
  simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  exact (mul_le_mul hPrefix hSuffix (Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun v _=>hs0 j v))) (pow_nonneg hδ _)).trans_eq (by rw [pow_add];ring)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioChainSplit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedInternalMass432
