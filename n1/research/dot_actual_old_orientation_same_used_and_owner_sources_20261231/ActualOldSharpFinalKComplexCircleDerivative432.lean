import ActualOldSharpFinalKComplexCirclePrice432

/-! Actual final merged K external complex marker is one
polynomial in its true real physical failed face count.
Exact complex derivative sums the actual marked factors
within this same final K, including w=0. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
variable (R:ActualOldMergedSelectedKRoster432 D K)

theorem actualOldSharpComplexFinalKCast432
    (η z:ℝ)(U:Config n)(i:K):
    actualOldSharpComplexFinalKScalar432 D R η (z:ℂ) U i=
      (actualOldSharpMergedKScalar432 D R η z U i:ℂ):=by
  unfold actualOldSharpComplexFinalKScalar432 actualOldSharpMergedKScalar432
  push_cast
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h:p∈actualOldStartupFailed432 η U <;>
    simp [actualOldSharpScalar432,h]

theorem actualOldSharpComplexFinalKMarkedCast432
    (η z:ℝ)(U:Config n)(i:K)(p:OldPlaquetteIndex n)
    (hp:p∈actualOldSharpFinalKMarkedFaces432 D R η U i):
    actualOldSharpComplexFinalKMarkedScalar432 D R η (z:ℂ) U i p=
      (actualOldSharpMergedKMarkedScalar432 D R η z U p i:ℂ):=by
  rw [actualOldSharpMergedKMarkedOwn432 D R η z U p
    (Finset.mem_filter.mp hp).2 i (Finset.mem_filter.mp hp).1]
  unfold actualOldSharpComplexFinalKMarkedScalar432
  rw [if_pos hp]
  push_cast
  apply Finset.prod_congr rfl
  intro q hq
  by_cases h:q∈actualOldStartupFailed432 η U <;>
    simp [actualOldSharpScalar432,h]

/-- Derivative of the actual selected final K marker factor,
one true marked positive face insertion per actual failed
face. The entire real physical test and owner remain fixed. -/
theorem actualOldSharpComplexFinalKScalarDerivative432
    (η:ℝ)(z:ℂ)(U:Config n)(i:K):
    HasDerivAt (fun w=>actualOldSharpComplexFinalKScalar432 D R η w U i)
      (∑p∈actualOldSharpFinalKMarkedFaces432 D R η U i,
        actualOldSharpComplexFinalKMarkedScalar432 D R η z U i p) z:=by
  simp_rw [actualOldSharpComplexFinalKCount432]
  let F:=actualOldSharpFinalKMarkedFaces432 D R η U i
  have he:(∑p∈F,actualOldSharpComplexFinalKMarkedScalar432 D R η z U i p)=
      (F.card:ℂ)*z^(F.card-1):=by
    calc
      _ = ∑p∈F,z^(F.card-1):=by
        apply Finset.sum_congr rfl
        intro p hp
        exact actualOldSharpComplexFinalKMarkedCount432 D R η z U i p hp
      _ = _:=by rw [Finset.sum_const,nsmul_eq_mul]
  rw [he]
  simpa [F] using (hasDerivAt_pow F.card z)

end
end Step17Source.Occupied.Marked
