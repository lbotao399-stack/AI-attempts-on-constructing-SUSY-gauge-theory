import ActualOldRegisteredPhysicalMatrixContinuous432
import ActualOldReverseJointHeldRawPredictorMeasurable432

/-! Exact original registeredOrdinaryInput.eval coordinate
Borel source, with own fields U(raw), Ubar(copy), V(held),
Q(raw tagged predictor). Complete original retained selector
is a finite intersection over its genuine face types. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualPhysicalRowsBuild851
  ActualPhysicalFlatSymbolEntry851 ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualRepairReferenceMeasurable851
open Set MeasureTheory scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]
variable {n m:ℕ}[NeZero n][NeZero m]
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (c:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Z→Config n)(V Q:Z→Config m)(R:ℕ)
variable (hU:Measurable U)(hB:Measurable Ubar)(hV:Measurable V)(hQ:Measurable Q)
local notation "X" => fun z=>registeredOrdinaryInput S step c v (U z) (Ubar z) (V z) (Q z) R
local notation "D" => fun z=>(X z).eval

theorem actualOldPlaquetteGroupContinuous432 {k:ℕ}[NeZero k](x:Site k)(μ ν:Fin 4):
    Continuous (fun U:Config k=>plaquetteGroup U x μ ν):=by
  unfold plaquetteGroup
  fun_prop

include hU in
theorem actualOldRegisteredFineChordMeasurable432(p:RegisteredFace n):
    Measurable (fun z=>(D z).r p):=
  (chordContinuous.comp (actualOldPlaquetteGroupContinuous432 p.1
    (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))).measurable.comp hU

include hV in
theorem actualOldRegisteredCoarseChordMeasurable432(p:RegisteredFace m):
    Measurable (fun z=>(D z).rc p):=
  (chordContinuous.comp (actualOldPlaquetteGroupContinuous432 p.1
    (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))).measurable.comp hV

include hV hQ in
theorem actualOldRegisteredNoiseGroupMeasurable432(b:RegisteredBond m):
    Measurable (fun z=>(X z).noiseGroup b):=
  ((measurable_pi_apply b).comp hV).mul
    (((measurable_pi_apply b).comp hQ).inv)

include hV hQ in
theorem actualOldRegisteredNoiseChordMeasurable432(b:RegisteredBond m):
    Measurable (fun z=>(D z).n b):=
  chordContinuous.measurable.comp
    (actualOldRegisteredNoiseGroupMeasurable432 S step c v U Ubar V Q R hV hQ b)

theorem actualOldRetainedSetMeasurable432 {A:Type*}[Fintype A]
    (r:Z→A→ℝ)(d:A→A→ℝ)(t s:ℝ)(hr:∀a,Measurable (fun z=>r z a))(p:A):
    MeasurableSet {z:Z|retained t s d (r z) p=true}:=by
  have hs:{z:Z|retained t s d (r z) p=true}=
    ⋂a:A,{z:Z|r z a≤t*Real.exp (d p a/s)}:=by
    ext z;simp [retained_iff]
  rw [hs]
  exact MeasurableSet.iInter (fun a=>measurableSet_le (hr a) measurable_const)

include hU in
theorem actualOldRegisteredFineMaskMeasurableSet432(p:RegisteredFace n):
    MeasurableSet {z:Z|(D z).mask p=true}:=
  actualOldRetainedSetMeasurable432 (fun z=>(D z).r) registeredFaceDistance v.t v.rsel
    (actualOldRegisteredFineChordMeasurable432 S step c v U Ubar V Q R hU) p

include hV in
theorem actualOldRegisteredCoarseMaskMeasurableSet432(p:RegisteredFace m):
    MeasurableSet {z:Z|(D z).maskc p=true}:=
  actualOldRetainedSetMeasurable432 (fun z=>(D z).rc) registeredFaceDistance v.tc v.rsel
    (actualOldRegisteredCoarseChordMeasurable432 S step c v U Ubar V Q R hV) p

include hU in
theorem actualOldRegisteredFineCoordMeasurable432(p:FC (RegisteredFace n)):
    Measurable (fun z=>(D z).fine p):=by
  classical
  have hk:∀q:RegisteredFace n×Fin 3,Measurable (fun z=>faceK (U z) q.1.1
      (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2):=fun q=>
    ((actualOldPhysicalCurvatureContinuous432 q.2).comp
      (actualOldPlaquetteGroupContinuous432 q.1.1 _ _)).measurable.comp hU
  by_cases h:p.2.1=0
  · simp only [Input.eval,physicalRows,registeredOrdinaryInput,h,if_true]
    exact measurable_const.mul (hk (p.1,p.2.2))
  · simp only [Input.eval,physicalRows,registeredOrdinaryInput,h,if_false,Matrix.mulVec,dotProduct]
    apply Finset.measurable_sum _
    intro q _
    exact ((actualOldCanonicalGaugeCoeffContinuous432 _ R _ _ _ _ _ _).measurable.comp hU).mul (hk q)

include hV in
theorem actualOldRegisteredCoarseCoordMeasurable432(p:CC (RegisteredFace m)):
    Measurable (fun z=>(D z).coarse p):=by
  classical
  have hk:∀q:RegisteredFace m×Fin 3,Measurable (fun z=>faceK (V z) q.1.1
      (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2):=fun q=>
    ((actualOldPhysicalCurvatureContinuous432 q.2).comp
      (actualOldPlaquetteGroupContinuous432 q.1.1 _ _)).measurable.comp hV
  by_cases h:p.2.1=0
  · simp only [Input.eval,physicalRows,registeredOrdinaryInput,h,if_true]
    exact measurable_const.mul (hk (p.1,p.2.2))
  · simp only [Input.eval,physicalRows,registeredOrdinaryInput,h,if_false,Matrix.mulVec,dotProduct]
    apply Finset.measurable_sum _
    intro q _
    exact ((actualOldRegisteredOutEllContinuous432 S step c (R/step.L) _ q).measurable.comp hV).mul (hk q)

include hV hQ in
theorem actualOldRegisteredNoiseCoordMeasurable432(p:BC (RegisteredBond m)):
    Measurable (fun z=>(D z).noise p):=
  measurable_const.mul ((actualOldPhysicalCurvatureContinuous432 p.2).measurable.comp
    (actualOldRegisteredNoiseGroupMeasurable432 S step c v U Ubar V Q R hV hQ p.1))

include hB hV in
theorem actualOldRegisteredMEntryMeasurable432
    (a:InputRow (RegisteredFace n) (RegisteredBond m))(b:CC (RegisteredFace m)):
    Measurable (fun z=>(D z).M a b):=by
  cases a with
  | inl f=>
    exact (actualOldRegisteredOrdinaryMfContinuous432 S step c R _ _ _ _ _ _).measurable.comp hB
  | inr q=>exact (actualOldRegisteredMnContinuous432 S step c (R/step.L) q b).measurable.comp hV

include hV in
theorem actualOldRegisteredNEntryMeasurable432(a:RegisteredComplement m)(b:CC (RegisteredFace m)):
    Measurable (fun z=>(D z).N a b):=
  (actualOldRegisteredNContinuous432 S step c (R/step.L) a b).measurable.comp hV

end
end Step17Source.Occupied.HardTwo
