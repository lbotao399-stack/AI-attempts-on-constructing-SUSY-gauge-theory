import ActualOldPhysicalAssignmentPullTransportVector432
import ActualThreeListPhysicalWeightedRead432

/-! Sum the actual common-shape transported assignment labels
at ONE fixed chart. This is exact signed reconstruction, never
used to replace the positive pre-sum. The entire h^n-normalized
pair read equals the output letter-weight map of the physical
h=1 read on exactly the same structural labels. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualWickRecordDecoration851 XuGap.ActualWickOrderedRecords851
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

theorem actualOldTransportedAssignmentSum_eq432
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)(h:ℝ):
    (∑d:ActualPhysicalAssignment key O C,
      actualPathAssignmentVector key O' C' h (actualPhysicalAssignmentTransport432 key ho hc d))=
      generatedActualVector (actualPhysicalOpenPullCoeff432 key ho)
        (actualPhysicalPairPullCoeff432 key hc) (fun _ p=>p.1) h:=by
  classical
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext out
  change actualOutputCoefficient out _=actualOutputCoefficient out _
  simp_rw [←actualOldPulledVector_eq_transported432 key ho hc _ h,
    map_sum,actualChartGeneratedVector_coeff432,actualGeneratedFullVectorExact,
    originalActualBaseVector_coeff]
  exact (actualGeneratedBaseExact _ _ _ h out).symm

theorem actualOldTransportedAssignmentSum_weight432
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)(h:ℝ)(hh:0<h):
    (h:ℂ)^n • (∑d:ActualPhysicalAssignment key O C,
      actualPathAssignmentVector key O' C' h (actualPhysicalAssignmentTransport432 key ho hc d))=
      actualExteriorLetterWeightMap (h:ℂ) (∑d:ActualPhysicalAssignment key O C,
        actualPathAssignmentVector key O' C' 1 (actualPhysicalAssignmentTransport432 key ho hc d)):=by
  rw [actualOldTransportedAssignmentSum_eq432 key ho hc h,
    actualOldTransportedAssignmentSum_eq432 key ho hc 1]
  exact actualPhysicalGeneratedVectorLetterWeight
    (actualPhysicalOpenPullCoeff432 key ho) (actualPhysicalPairPullCoeff432 key hc)
    (fun _ p=>p.1) h hh

end
end Step17Source.Occupied.Marked
