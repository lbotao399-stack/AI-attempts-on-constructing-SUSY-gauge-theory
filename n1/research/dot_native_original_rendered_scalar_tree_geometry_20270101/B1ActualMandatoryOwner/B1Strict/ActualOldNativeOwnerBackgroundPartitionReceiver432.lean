import ActualOldNativeOwnerProfileHaarFactorSplit432
/-! Explicit full owner/background product regroup receiver.
An actual installed owner registry must supply the complete key
assignment and its exact fibers, including none/background. This
theorem does not construct or replace that original assignment. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
noncomputable section
variable {K O:Type}[Fintype K][Fintype O][DecidableEq O]
theorem actualOldNativeOwnerBackgroundProduct432
    (ownerOf:K→Option O)(fiber:Option O→Finset K)(f:K→ℂ)
    (hFiber:∀o:Option O,fiber o=Finset.univ.filter (fun k=>ownerOf k=o)):
    (∏k:K,f k)=(∏k∈fiber none,f k)*(∏o:O,∏k∈fiber (some o),f k):=by
  classical
  have h: (∏o:Option O,∏k∈fiber o,f k)=∏k:K,f k:=by
    simp_rw [hFiber]
    exact Finset.prod_fiberwise Finset.univ ownerOf f
  rw [Fintype.prod_option] at h
  exact h.symm
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeOwnerBackgroundProduct432
