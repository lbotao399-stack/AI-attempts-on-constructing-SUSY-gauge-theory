import ActualCompressionPathReadAgreement432
import ActualOccupiedCountableRootLog432

/-! Rooted physical scalar contour path read agreement. The literal
log trace uses a fixed compressed root and one common actual
path shape for every contour value. A contour path cannot change
its read support as ζ moves; actual first variable source has
definitional shape and identical read lists for all ζ. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {I Read:Type}{agree:Read→Prop}

structure ActualRootContourReadAgreement432
    (A B:ActualRootContourPathFamily I Read)(agree:Read→Prop) where
  atZero:ActualCountablePathReadAgreement432 (A.bank 0) (B.bank 0) agree
  atValue:∀ζ,ActualCountablePathReadAgreement432 (A.bank ζ) (B.bank ζ) agree
  transportA:∀ζ i j p,(A.bank ζ).reads i j (A.sameShape ζ i j p)=(A.bank 0).reads i j p
  commute:∀ζ i j p,
    (atValue ζ).shape i j (A.sameShape ζ i j p)=
      B.sameShape ζ i j (atZero.shape i j p)

theorem actualRootLogPathReadEq432
    {A B:ActualRootContourPathFamily I Read}
    (h:ActualRootContourReadAgreement432 A B agree)
    (lo hi:ℝ)(i:I)(p:(A.bank 0).Path i i)
    (hr:∀e∈(A.bank 0).reads i i p,agree e):
    actualRootLogPathCoeff A lo hi i p=
      actualRootLogPathCoeff B lo hi i (h.atZero.shape i i p):=by
  unfold actualRootLogPathCoeff
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  let ζ:=actualCompressionContourPoint lo hi t
  have hcoeff: (A.bank ζ).coeff i i (A.sameShape ζ i i p)=
      (B.bank ζ).coeff i i (B.sameShape ζ i i (h.atZero.shape i i p)):=by
    rw [←h.commute]
    apply (h.atValue ζ).coefficient
    intro e he
    apply hr e
    rw [←h.transportA ζ i i p]
    exact he
  change Complex.log ζ*Matrix.trace ((A.bank ζ).coeff i i (A.sameShape ζ i i p))*
    actualCompressionContourSpeed hi t=
      Complex.log ζ*Matrix.trace ((B.bank ζ).coeff i i
        (B.sameShape ζ i i (h.atZero.shape i i p)))*actualCompressionContourSpeed hi t
  rw [hcoeff]

/-- Literal raw-minus-flat contour scalar at same compressed root.
The flat bank is the same fitted fixed reference; not a new fit.
Reassociation of the entire trace is never used. -/
theorem actualRootLogPathDifferenceReadEq432
    {A B F:ActualRootContourPathFamily I Read}
    (h:ActualRootContourReadAgreement432 A B agree)
    (a:∀i,(A.bank 0).Path i i≃(F.bank 0).Path i i)
    (b:∀i,(B.bank 0).Path i i≃(F.bank 0).Path i i)
    (hm:∀i p,a i p=b i (h.atZero.shape i i p))
    (lo hi:ℝ)(i:I)(p:(A.bank 0).Path i i)
    (hr:∀e∈(A.bank 0).reads i i p,agree e):
    actualRootLogPathDifference A F a lo hi i p=
      actualRootLogPathDifference B F b lo hi i (h.atZero.shape i i p):=by
  unfold actualRootLogPathDifference
  rw [actualRootLogPathReadEq432 h lo hi i p hr,hm]

end
end Step17Source.Occupied.Marked
