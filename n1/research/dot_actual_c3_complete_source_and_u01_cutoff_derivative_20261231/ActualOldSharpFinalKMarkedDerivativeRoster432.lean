import ActualOldSharpFinalKMagnitudeReentry432

/-! Exact total original sharp external scalar derivative
on the true FINAL merged K ordered exterior product.
Sum only genuine η-failed positive physical p; all other
total derivative labels zero. Each marked p has its
original unique owner; no extra scalar density or /z.
Source-only, before original normalized connected log. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]

theorem actualOldSharpMarkedSumFailed432
    (η z:ℝ)(U:Config n):
    (∑p:OldPlaquetteIndex n,actualOldSharpMarkedScalar432 η z U p)=
      ∑p∈actualOldStartupFailed432 η U,actualOldSharpMarkedScalar432 η z U p:=by
  classical
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  simp [actualOldSharpMarkedScalar432,hp]

/-- Exact exterior derivative roster sum in terms of the
actual scalar derivative. Base whole K remains original
ordered product, local marker read unchanged. -/
theorem actualOldSharpFinalKMarkedDerivativeRoster432
    (t η z:ℝ)(ht:t≤η)(U:Config n)(r:ℕ)
    (R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U r) K)
    (hCover:∀q:OldPlaquetteIndex n,
      ∀hq:actualOldStartupTouched432 (actualOldStartupFlagGeometry432 t U r).flags q,
      ∃i∈R.keys,(actualOldStartupFlagGeometry432 t U r).owner432 q hq∈R.members i)
    (wholeK:K→OldInheritedExt432 n):
    (∑p∈actualOldStartupFailed432 η U,
      actualOldSharpMergedKMarkedProductValue432
        (actualOldStartupFlagGeometry432 t U r) R η z U p wholeK)=
      (deriv (fun s:ℝ=>actualOldSharpWeight432 η s U) z:ℂ) • (R.keys.map wholeK).prod:=by
  classical
  rw [(actualOldSharpWeightDeriv432 η z U).deriv,actualOldSharpMarkedSumFailed432]
  push_cast
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro p hp
  exact actualOldSharpMergedKMarkedProductValueExact432 t η z ht U r R hCover p hp wholeK

end
end Step17Source.Occupied.Marked
