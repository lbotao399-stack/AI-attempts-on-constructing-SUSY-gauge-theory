import ActualOldNativeRatioAllLabelAbsolute432
/-! All-depth original label root-mass bound without a volume factor.
Generic receipt for the actual complete linear and quadratic degree
label roster. Every individual label is the same original decoder.
-/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
set_option maxHeartbeats 1500000
theorem actualOldNativeRatioRootMassFromDegree432(f:RatioLabel G I→ℝ)(hf:∀l,0≤f l)
    (L:ℝ)(k:ℕ→ℝ)(hk:Summable k)
    (hL:(∑i:I,f (.linear i))≤L)
    (hK:∀n,(∑i:I,∑j:I,∑x:G,∑p:Fin n→G,f (.quadratic i j x (List.ofFn p)))≤k n):
    Summable f ∧ (∑'l,f l)≤L+∑'n,k n:=by
  classical
  let e:=actualOldNativeRatioAllLabelEquiv432 (G:=G) (I:=I)
  let F:=fun l:I⊕(Σ n:ℕ,ActualOldNativeQuadraticRatioRoster432 G I n)=>f (actualOldNativeRatioAllLabelDecode432 l)
  let deg:=fun n:ℕ=>∑i:I,∑j:I,∑x:G,∑p:Fin n→G,f (.quadratic i j x (List.ofFn p))
  have hdeg:Summable deg:=Summable.of_nonneg_of_le
    (fun n=>Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun x _=>Finset.sum_nonneg fun p _=>hf _) hK hk
  have hlin:Summable (F∘Sum.inl):=Summable.of_finite
  have hquad0:Summable (fun r:Σ n:ℕ,ActualOldNativeQuadraticRatioRoster432 G I n=>f (actualOldNativeQuadraticRatioDecoder432 r.1 r.2)):=by
    apply (summable_sigma_of_nonneg (fun r=>hf _)).2
    refine ⟨fun n=>Summable.of_finite,?_⟩
    simpa only [tsum_fintype,Fintype.sum_prod_type,actualOldNativeQuadraticRatioDecoder432,deg] using hdeg
  have hquad:Summable (F∘Sum.inr):=hquad0
  have hF:Summable F:=Summable.sum F hlin hquad
  have hsum:Summable f:=e.summable_iff.mp hF
  refine ⟨hsum,?_⟩
  rw [←e.tsum_eq f]
  change (∑'l,F l)≤_
  rw [Summable.tsum_sum hlin hquad]
  change (∑'i:I,f (.linear i))+(∑'r:Σ n:ℕ,ActualOldNativeQuadraticRatioRoster432 G I n,
     f (actualOldNativeQuadraticRatioDecoder432 r.1 r.2))≤_
  rw [hquad0.tsum_sigma]
  simp only [tsum_fintype,Fintype.sum_prod_type,actualOldNativeQuadraticRatioDecoder432]
  exact add_le_add hL (hdeg.tsum_le_tsum hK hk)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioRootMassFromDegree432
