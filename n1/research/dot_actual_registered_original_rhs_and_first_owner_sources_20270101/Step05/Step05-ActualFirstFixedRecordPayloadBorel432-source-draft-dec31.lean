import OriginalActualWickGeneratedBase851
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Borel read on the literal original finite signed Wick assignment.
The structure, target, valid matching and sign are fixed by the
actual selected record; only actual physical numerical coefficients
vary on the joint frozen/Used chart. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851 ActualOrderedPathProduct851
 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851 XuGap.MagneticGrid MeasureTheory
open scoped BigOperators
noncomputable section
variable {X:Type*}[MeasurableSpace X]{n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
variable (a:X→∀i,O i→ℂ)(c:X→∀i j,P i j→ℂ)
variable (target:∀i,O i→Out)(h:ℝ)
variable (ha:∀i p,Measurable (fun x=>a x i p))
variable (hc:∀i j p,Measurable (fun x=>c x i j p))

theorem actualFirstAssignedCoeffMeasurable432 (i:Fin n)(d:SlotChoice (O:=O) (P:=P) i):
    Measurable (fun x=>actualAssignedCoeff (a x) (c x) h i d):=by
  cases d with
  | inl p=>exact ha i p
  | inr q=>
    cases q with
    | inl p=>exact (hc i p.1 p.2).div_const _
    | inr u=>exact measurable_const

theorem actualFirstRecordPathReadMeasurable432 (out:Finset Out)
    (t:WickRecord (Fin n))(d:∀i,SlotChoice (O:=O) (P:=P) i):
    Measurable (fun x=>actualRecordPathRead (a x) (c x) target h out t d):=by
  classical
  by_cases hm:generatedMatch t d
  · have he:∀x,actualRecordPathRead (a x) (c x) target h out t d=
      (t.sign*((List.finRange n).map (fun i=>actualAssignedCoeff (a x) (c x) h i (d i))).prod)*
      actualOutputCoefficient out
        (openProduct (signedBasis Out) ((List.finRange n).filterMap
          (fun i=>actualAssignedTarget target i (d i)))):=by
      intro x
      unfold actualRecordPathRead markedSlotValue
      unfold generatedMatch at hm
      simp only [hm,if_true]
      rw [actualOrderedProductFinRange,actualAssignedKernelProduct,smul_smul,map_smul]
      rfl
    simp_rw [he]
    have hp:Measurable (fun x=>((List.finRange n).map
      (fun i=>actualAssignedCoeff (a x) (c x) h i (d i))).prod):=by
      generalize List.finRange n=ls
      induction ls with
      | nil=>exact measurable_const
      | cons i ls ih=>
        simp only [List.map_cons,List.prod_cons]
        exact (actualFirstAssignedCoeffMeasurable432 a c h ha hc i (d i)).mul ih
    exact (measurable_const.mul hp).mul measurable_const
  · have he:∀x,actualRecordPathRead (a x) (c x) target h out t d=0:=fun x=>
      actualRecordPathMismatchZero (a x) (c x) target h out t d hm
    simp_rw [he]
    exact measurable_const

theorem actualFirstGeneratedPayloadMeasurable432 (out:Finset Out)
    (d:∀i,SlotChoice (O:=O) (P:=P) i):
    Measurable (fun x=>generatedActualPayload (a x) (c x) target h out d):=by
  classical
  unfold generatedActualPayload
  exact Finset.measurable_sum _ (fun t _=>
    actualFirstRecordPathReadMeasurable432 a c target h ha hc out t d)

theorem actualFirstOriginalBaseReadMeasurable432 (out:Finset Out):
    Measurable (fun x=>originalActualBaseRead (a x) (c x) target h out):=by
  classical
  simp_rw [actualGeneratedBaseExact]
  exact Finset.measurable_sum _ (fun d _=>
    actualFirstGeneratedPayloadMeasurable432 a c target h ha hc out d)
end
end XuGap.ActualWickGeneratedBase851
