import ActualOldNativeRootLogPathRead432
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory
noncomputable section
variable {I Read:Type}
/-- Exact original root contour scalar; equality of the same
diagonal trace at each literal contour point preserves the integral. -/
theorem actualOldNativeRootLogCoeffCongrTrace432
    (A B:ActualOldNativeRootContourFamily432 I Read)(lo hi:ℝ)(i:I)
    (p:(A.bank 0).Path i i)(q:(B.bank 0).Path i i)
    (h:∀ζ,((A.bank ζ).coeff i i ((A.shape ζ).shape i i p)).trace=
      ((B.bank ζ).coeff i i ((B.shape ζ).shape i i q)).trace):
    actualOldNativeRootLogPathCoeff432 A lo hi i p=actualOldNativeRootLogPathCoeff432 B lo hi i q:=by
  unfold actualOldNativeRootLogPathCoeff432
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [h]

theorem actualOldNativeRootLogDifferenceCongrTrace432
    (A B C:ActualOldNativeRootContourFamily432 I Read)
    (a:∀i,(A.bank 0).Path i i≃(C.bank 0).Path i i)
    (b:∀i,(B.bank 0).Path i i≃(C.bank 0).Path i i)
    (lo hi:ℝ)(i:I)(p:(A.bank 0).Path i i)(q:(B.bank 0).Path i i)
    (hFlat:a i p=b i q)
    (h:∀ζ,((A.bank ζ).coeff i i ((A.shape ζ).shape i i p)).trace=
      ((B.bank ζ).coeff i i ((B.shape ζ).shape i i q)).trace):
    actualOldNativeRootLogPathDifference432 A C a lo hi i p=
      actualOldNativeRootLogPathDifference432 B C b lo hi i q:=by
  unfold actualOldNativeRootLogPathDifference432
  rw [hFlat,actualOldNativeRootLogCoeffCongrTrace432 A B lo hi i p q h]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootLogCoeffCongrTrace432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootLogDifferenceCongrTrace432
