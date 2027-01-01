import Step05ActualCompleteAllRolePhysicalAssignmentDifference432
import ActualThreeListBranchPathAllOutput432
import ActualGeneratedFullVector432

/-! Exact actual signed generated output vector difference from the
existing common-label positive pre-sum. All original branches,
dependent assignment labels and exterior outputs survive. No
abstract replacement W or new output coefficient oracle. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
  OriginalActualThreeListOpenPairPaths851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickPhysicalKey851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualRecordPathAssignments851
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

section Branch
variable {K Out:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)
local instance openOccurrenceFinite432 (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance pairOccurrenceFinite432 (i:Fin n)(j:K):Fintype (C.Path (key i) j):=
  C.finite (key i) j

theorem actualPhysicalBranchScalarDiffVector432
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)
    (h:ℝ)(aP aM:ℂ):
    actualExteriorL1
      (aP • actualWeightedPathVector key {O with coef:=oP} {C with coef:=cP} h-
       aM • actualWeightedPathVector key {O with coef:=oM} {C with coef:=cM} h)≤
      actualPhysicalScalarAssignmentDifferencePreSum432 key O C oP oM cP cM h aP aM:=by
  classical
  unfold actualExteriorL1 actualWeightedPathVector
  simp_rw [map_sub,map_smul,smul_eq_mul,generatedActualVector_coeff]
  unfold actualPhysicalScalarAssignmentDifferencePreSum432
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro out _
  change ‖aP*(∑d:∀i,SlotChoice (O:=OpenOccurrence key O)
      (P:=fun i j=>C.Path (key i) (key j)) i,
        generatedActualPayload (fun i q=>oP (key i) q.1 q.2)
          (fun i j=>cP (key i) (key j)) (fun _ p=>p.1) h out d)-
    aM*(∑d:∀i,SlotChoice (O:=OpenOccurrence key O)
      (P:=fun i j=>C.Path (key i) (key j)) i,
        generatedActualPayload (fun i q=>oM (key i) q.1 q.2)
          (fun i j=>cM (key i) (key j)) (fun _ p=>p.1) h out d)‖≤_
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact norm_sum_le _ _
end Branch

variable {N M:ℕ+}

def actualCompleteCommonOCPhysicalSource432
    (raw:Paper.Grassmann N)(old:InheritedPhysicalExt N)
    (comp:List (List (PhysicalComparisonTerm (Slot N))))
    (O:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (C:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (o:∀i j,O.Path i j→ℂ)(p:∀i j,C.Path i j→ℂ)(h:ℝ):GraphExt (Slot M):=
  ∑A:Finset (Slot N),∑B:Finset (SignedSlot (Slot N)),∑D:Finset (SignedSlot (Slot N)),
    ((h:ℂ)^(actualThreeListBranchWord A B D).length*
      actualThreeListBranchScalar raw old comp A B D) •
      actualWeightedPathVector (actualThreeListBranchKey A B D)
        {O with coef:=o} {C with coef:=p} h

theorem actualCompleteCommonOCPhysicalSource_exact432
    (raw:Paper.Grassmann N)(old:InheritedPhysicalExt N)
    (comp:List (List (PhysicalComparisonTerm (Slot N))))
    (Pplus J Pc Pminus P M0 Mc:PathMatrix (Slot N) (Slot N))
    (Ep:PathMatrix (Slot M) (Slot N))(Eh:PathMatrix (Slot N) (Slot M))(h:ℝ):
    let O:=actualOpenPath Pplus J Pc Pminus P Ep Eh
    let C:=actualContinuedPairPath Pplus J Pc Pminus P M0 Mc
    actualCompleteCommonOCPhysicalSource432 raw old comp O C O.coef C.coef h=
      actualCompleteWeightedPhysicalPathSource raw old comp Pplus J Pc Pminus P M0 Mc Ep Eh h:=by
  dsimp only
  unfold actualCompleteCommonOCPhysicalSource432 actualCompleteWeightedPhysicalPathSource
    actualBranchWeightedPathVector
  rfl

theorem actualCompleteCommonOCPhysicalSourceDifference432
    (rawP rawM:Paper.Grassmann N)(oldP oldM:InheritedPhysicalExt N)
    (compP compM:List (List (PhysicalComparisonTerm (Slot N))))
    (O:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (C:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h:ℝ)(hh:0<h):
    actualExteriorL1
      (actualCompleteCommonOCPhysicalSource432 rawP oldP compP O C oP cP h-
       actualCompleteCommonOCPhysicalSource432 rawM oldM compM O C oM cM h)≤
      actualCompleteAllRolePhysicalAssignmentDifference432 rawP rawM oldP oldM compP compM
        O C oP oM cP cM h:=by
  classical
  unfold actualCompleteCommonOCPhysicalSource432 actualCompleteAllRolePhysicalAssignmentDifference432
  simp_rw [←Finset.sum_sub_distrib,mul_smul,←smul_sub]
  refine (actualExteriorL1_sum' _).trans ?_
  apply Finset.sum_le_sum
  intro A _
  refine (actualExteriorL1_sum' _).trans ?_
  apply Finset.sum_le_sum
  intro B _
  refine (actualExteriorL1_sum' _).trans ?_
  apply Finset.sum_le_sum
  intro D _
  rw [actualExteriorL1_smul',norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left
    (actualPhysicalBranchScalarDiffVector432 (actualThreeListBranchKey A B D)
      O C oP oM cP cM h
      (actualThreeListBranchScalar rawP oldP compP A B D)
      (actualThreeListBranchScalar rawM oldM compM A B D))
    (pow_nonneg hh.le _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCompleteCommonOCPhysicalSourceDifference432
