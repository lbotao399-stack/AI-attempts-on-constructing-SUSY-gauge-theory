import OriginalActualWickGeneratedBase851
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
  ActualWickUniqueness851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851
  XuGap.MagneticGrid
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
variable (a:Z→∀i,O i→ℂ)(c:Z→∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
variable (ha:∀i p,Measurable (fun z=>a z i p))(hc:∀i j p,Measurable (fun z=>c z i j p))
include ha hc
theorem actualOldNativeAssignedCoeffMeasurable432
    (i:Fin n)(d:SlotChoice (O:=O) (P:=P) i):
    Measurable (fun z=>actualAssignedCoeff (a z) (c z) h i d):=by
  rcases d with v|⟨v|v⟩
  · exact ha i v
  · exact (hc i v.1 v.2).div_const _
  · exact measurable_const

theorem actualOldNativeRecordPathReadMeasurable432
    (out:Finset Out)(t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i):
    Measurable (fun z=>actualRecordPathRead (a z) (c z) target h out t d):=by
  classical
  by_cases hm:generatedMatch t d
  · have heq (z:Z):actualRecordPathRead (a z) (c z) target h out t d=
        (t.sign*(∏i,actualAssignedCoeff (a z) (c z) h i (d i)))*
          actualOutputCoefficient out (openProduct (signedBasis Out)
            ((List.finRange n).filterMap (fun i=>actualAssignedTarget target i (d i)))):=by
      unfold actualRecordPathRead markedSlotValue
      unfold generatedMatch at hm
      simp only [hm,if_true]
      rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul]
      simp only [smul_eq_mul]
      rw [←List.prod_toFinset _ (List.nodup_finRange n)]
      have he:(List.finRange n).toFinset=(Finset.univ:Finset (Fin n)):=by ext i; simp
      rw [he]
    rw [funext heq]
    exact (measurable_const.mul (Finset.measurable_fun_prod _
      (fun i _=>actualOldNativeAssignedCoeffMeasurable432 a c h ha hc i (d i)))).mul measurable_const
  · have heq:(fun z=>actualRecordPathRead (a z) (c z) target h out t d)=(fun _=>0):=
      funext (fun z=>actualRecordPathMismatchZero (a z) (c z) target h out t d hm)
    rw [heq]
    exact measurable_const

theorem actualOldNativeOriginalWickBaseMeasurable432(out:Finset Out):
    Measurable (fun z=>originalActualBaseRead (a z) (c z) target h out):=by
  classical
  have heq (z:Z):originalActualBaseRead (a z) (c z) target h out=
      ∑d:∀i,SlotChoice (O:=O) (P:=P) i,
        ∑t∈actualOrderedRecordRoster n,actualRecordPathRead (a z) (c z) target h out t d:=by
    rw [actualGeneratedBaseExact]
    rfl
  rw [funext heq]
  exact Finset.measurable_fun_sum _ (fun d _=>Finset.measurable_fun_sum _
    (fun t _=>actualOldNativeRecordPathReadMeasurable432 a c target h ha hc out t d))
end
end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualOldNativeAssignedCoeffMeasurable432
#print axioms XuGap.ActualWickGeneratedBase851.actualOldNativeRecordPathReadMeasurable432
#print axioms XuGap.ActualWickGeneratedBase851.actualOldNativeOriginalWickBaseMeasurable432
