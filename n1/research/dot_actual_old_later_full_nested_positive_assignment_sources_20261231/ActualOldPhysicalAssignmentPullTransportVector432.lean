import ActualOldPhysicalAssignmentRelabelVectorEq432
import ActualChartUniformGeneratedPostWick432

/-! The actual transported chosen physical assignment vector
equals the common-label vector with the NEW chart's actual
pulled numerical coefficients, even if the old and new
values differ. This is the structural prerequisite for a
sum of chart suprema over original actual path labels. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualWickRecordDecoration851 XuGap.ActualWickOrderedRecords851
open XuGap.ActualGeneratedPathRow851 XuGap.ActualOrderedPathProduct851
open scoped BigOperators
noncomputable section
variable {K Out Read:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)
variable {O O':PathMatrix K Out}{C C':PathMatrix K K}
variable {o:ActualPathReadRegistry432 O Read}{o':ActualPathReadRegistry432 O' Read}
variable {c:ActualPathReadRegistry432 C Read}{c':ActualPathReadRegistry432 C' Read}
variable {agree:Read→Prop}
local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C.Path (key i) j):=C.finite (key i) j
local instance (i:Fin n):Fintype (OpenOccurrence key O' i):=by
  letI:∀out:Out,Fintype (O'.Path (key i) out):=fun out=>O'.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C'.Path (key i) j):=C'.finite (key i) j

theorem actualOldPulledVector_eq_transported432
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)
    (d:ActualPhysicalAssignment key O C)(h:ℝ):
    actualChartGeneratedVector432
      (fun _:Unit=>actualPhysicalOpenPullCoeff432 key ho)
      (fun _:Unit=>actualPhysicalPairPullCoeff432 key hc)
      (fun _ p=>p.1) h () d=
    actualPathAssignmentVector key O' C' h
      (actualPhysicalAssignmentTransport432 key ho hc d):=by
  classical
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext out
  change actualOutputCoefficient out (actualChartGeneratedVector432
      (fun _:Unit=>actualPhysicalOpenPullCoeff432 key ho)
      (fun _:Unit=>actualPhysicalPairPullCoeff432 key hc)
      (fun _ p=>p.1) h () d)=
    actualOutputCoefficient out (actualPathAssignmentVector key O' C' h
      (actualPhysicalAssignmentTransport432 key ho hc d))
  rw [actualChartGeneratedVector_coeff432,actualPathAssignmentVector_coeff]
  unfold generatedActualPayload
  apply Finset.sum_congr rfl
  intro t ht
  unfold actualRecordPathRead
  apply congrArg (fun V=>actualOutputCoefficient out (t.sign • V))
  apply congrArg (actualOrderedProduct n)
  funext i
  rcases hd:d i with p|⟨p|p⟩ <;>
    simp [actualPhysicalAssignmentTransport432,actualPhysicalAssignedSlotTransport432,
      actualPhysicalOpenPullCoeff432,actualPhysicalPairPullCoeff432,hd,
      markedSlotValue,generatedSlotDecoration,actualPathChoiceKey,assignedTrueKernel,
      openCoefficient,pairCoefficient]

end
end Step17Source.Occupied.Marked
