import ActualFullSelectedAssignmentPreSum432
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualWickGeneratedBase851 ActualWickOrderedRecords851
  ActualRecordPathAssignments851 ActualWickRecordDecoration851 ActualSignedWickAssignmentRead851
  ActualExteriorCoefficientRead851 ActualOrderedPathProduct851
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

def actualOldNativeWickStaticWordCoefficient432
    (target:∀i,O i→Out)(out:Finset Out)(d:∀i,SlotChoice (O:=O) (P:=P) i):ℂ:=
  actualOutputCoefficient out (openProduct (signedBasis Out)
    ((List.finRange n).filterMap (fun i=>actualAssignedTarget target i (d i))))

def actualOldNativeWickStaticAssignmentSign432
    (target:∀i,O i→Out)(out:Finset Out)(d:∀i,SlotChoice (O:=O) (P:=P) i):ℂ:=by
  classical
  exact (∑t∈actualOrderedRecordRoster n,if generatedMatch t d then t.sign else 0)*
    actualOldNativeWickStaticWordCoefficient432 target out d

local instance (t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i):Decidable (generatedMatch t d):=Classical.propDecidable _
theorem actualOldNativeWickRecordScalarProduct432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i):
    actualRecordPathRead a c target h out t d=
      (if generatedMatch t d then t.sign else 0)*
        actualOldNativeWickStaticWordCoefficient432 target out d*
        (∏i,actualAssignedCoeff a c h i (d i)):=by
  classical
  by_cases hm:generatedMatch t d
  · unfold actualRecordPathRead actualOldNativeWickStaticWordCoefficient432
    unfold markedSlotValue
    have hm' := hm
    unfold generatedMatch at hm'
    simp only [hm,hm',if_true]
    rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul]
    simp only [smul_eq_mul]
    rw [←List.prod_toFinset _ (List.nodup_finRange n)]
    have he:(List.finRange n).toFinset=(Finset.univ:Finset (Fin n)):=by ext i; simp
    rw [he]
    ring
  · rw [actualRecordPathMismatchZero a c target h out t d hm,if_neg hm,zero_mul,zero_mul]

theorem actualOldNativeWickAssignmentScalarProduct432
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (out:Finset Out)(d:∀i,SlotChoice (O:=O) (P:=P) i):
    generatedActualPayload a c target h out d=
      actualOldNativeWickStaticAssignmentSign432 target out d*
        ∏i,actualAssignedCoeff a c h i (d i):=by
  classical
  unfold generatedActualPayload actualOldNativeWickStaticAssignmentSign432
  simp_rw [actualOldNativeWickRecordScalarProduct432,Finset.sum_mul]
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeWickRecordScalarProduct432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeWickAssignmentScalarProduct432
