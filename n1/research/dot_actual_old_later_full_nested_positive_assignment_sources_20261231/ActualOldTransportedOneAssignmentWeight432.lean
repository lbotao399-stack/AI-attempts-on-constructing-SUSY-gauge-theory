import ActualOldSelectedAssignmentTermwiseWeight432
import ActualOldPhysicalAssignmentPullTransportVector432

/-! Exact termwise physical h map on one transported actual
physical assignment, before any selected-component mask.
This is stronger than the old full d-sum theorem. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851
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

theorem actualOldTransportedOneAssignment_weight432
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)
    (h:ℝ)(hh:0<h)(d:ActualPhysicalAssignment key O C):
    (h:ℂ)^n • actualPathAssignmentVector key O' C' h (actualPhysicalAssignmentTransport432 key ho hc d)=
      actualExteriorLetterWeightMap (h:ℂ)
        (actualPathAssignmentVector key O' C' 1 (actualPhysicalAssignmentTransport432 key ho hc d)):=by
  rw [←actualOldPulledVector_eq_transported432 key ho hc d h,
    ←actualOldPulledVector_eq_transported432 key ho hc d 1]
  exact actualOldChartGeneratedVectorWeight432
    (fun _:Unit=>actualPhysicalOpenPullCoeff432 key ho)
    (fun _:Unit=>actualPhysicalPairPullCoeff432 key hc)
    (fun _ p=>p.1) () h hh d

end
end Step17Source.Occupied.Marked
