import ActualOldOrdinaryRegisteredMatrixBorel432
import ActualOldOriginalSixRowsFieldsBorel432
import Mathlib.Tactic.FunProp

/-! Exact original registeredOrdinaryInput.eval coordinate
Borel source, with own fields U(raw), Ubar(copy), V(held),
Q(raw tagged predictor). Complete original retained selector
is a finite intersection over its genuine face types. -/
namespace Step17Source.Occupied.HardTwo
open XuGap ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualPhysicalRowsBuild851
  ActualPhysicalFlatSymbolEntry851 ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualU1AdjointAlgebraU01
open Set MeasureTheory
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {Z:Type}[MeasurableSpace Z]
variable {n m:ℕ}[NeZero n][NeZero m]
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (c:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Z→Config n)(V Q:Z→Config m)(R:ℕ)
variable (hU:Measurable U)(hB:Measurable Ubar)(hV:Measurable V)(hQ:Measurable Q)
local notation "X" => fun z=>registeredOrdinaryInput S step c v (U z) (Ubar z) (V z) (Q z) R
local notation "D" => fun z=>(X z).eval

theorem actualOldOrdinaryChordContinuous432:Continuous chord:=by
  unfold chord traceReal fundamental ActualSU2HaarU01.mat
  fun_prop

theorem actualOldPhysicalCurvatureContinuous432(a:Fin 3):
    Continuous (fun u:SU2=>curvature u a):=by
  unfold curvature colorCoeff traceReal Matrix.trace fundamental ActualSU2HaarU01.mat
  fun_prop

theorem actualOldPlaquetteGroupContinuous432 {k:ℕ}[NeZero k](x:Site k)(μ ν:Fin 4):
    Continuous (fun U:Config k=>plaquetteGroup U x μ ν):=by
  unfold plaquetteGroup
  fun_prop

include hU in
theorem actualOldRegisteredFineChordMeasurable432(p:RegisteredFace n):
    Measurable (fun z=>(D z).r p):=
  (actualOldOrdinaryChordContinuous432.comp (actualOldPlaquetteGroupContinuous432 p.1
    (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))).measurable.comp hU

include hV in
theorem actualOldRegisteredCoarseChordMeasurable432(p:RegisteredFace m):
    Measurable (fun z=>(D z).rc p):=
  (actualOldOrdinaryChordContinuous432.comp (actualOldPlaquetteGroupContinuous432 p.1
    (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))).measurable.comp hV

include hV hQ in
theorem actualOldRegisteredNoiseGroupMeasurable432(b:RegisteredBond m):
    Measurable (fun z=>(X z).noiseGroup b):=
  ((measurable_pi_apply b).comp hV).mul
    (((measurable_pi_apply b).comp hQ).inv)

include hV hQ in
theorem actualOldRegisteredNoiseChordMeasurable432(b:RegisteredBond m):
    Measurable (fun z=>(D z).n b):=
  actualOldOrdinaryChordContinuous432.measurable.comp
    (actualOldRegisteredNoiseGroupMeasurable432 S step c v U Ubar V Q R hV hQ b)

theorem actualOldRetainedSetMeasurable432 {A:Type}[Fintype A]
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
    apply Finset.measurable_fun_sum _
    intro q _
    exact ((actualOldOrdinaryCanonicalGaugeCoeffBorel432 _ R _ _ _ _ _ _).comp hU).mul (hk q)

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
    apply Finset.measurable_fun_sum _
    intro q _
    exact ((actualOldRegisteredOutEllBorel432 S step c (R/step.L) _ q).comp hV).mul (hk q)

include hV hQ in
theorem actualOldRegisteredNoiseCoordMeasurable432(p:BC (RegisteredBond m)):
    Measurable (fun z=>(D z).noise p):=by
  change Measurable (fun z=>Real.sqrt step.κ * curvature ((V z) p.1*((Q z) p.1)⁻¹) p.2)
  exact measurable_const.mul ((actualOldPhysicalCurvatureContinuous432 p.2).measurable.comp
    (actualOldRegisteredNoiseGroupMeasurable432 S step c v U Ubar V Q R hV hQ p.1))

include hB hV in
theorem actualOldRegisteredMEntryMeasurable432
    (a:InputRow (RegisteredFace n) (RegisteredBond m))(b:CC (RegisteredFace m)):
    Measurable (fun z=>(D z).M a b):=by
  cases a with
  | inl f=>
    exact (actualOldRegisteredOrdinaryMfBorel432 S step c R _ _ _ _ _ _).comp hB
  | inr q=>exact (actualOldRegisteredMnBorel432 S step c (R/step.L) q b).comp hV

include hV in
theorem actualOldRegisteredNEntryMeasurable432(a:RegisteredComplement m)(b:CC (RegisteredFace m)):
    Measurable (fun z=>(D z).N a b):=
  (actualOldRegisteredNBorel432 S step c (R/step.L) a b).comp hV


include hU hB hV hQ in
/-- The original registered input itself supplies all seventeen literal
primitive row field Borel hypotheses. Same U raw, Ubar copied, V and Q
on their actual physical path rosters. No independent numerical M or N. -/
theorem actualOldRegisteredRowsFieldsBorel432:
    ActualRowsFieldsBorel432 (fun z:Z=>(registeredOrdinaryInput S step c v (U z) (Ubar z) (V z) (Q z) R).eval):=by
  refine ⟨measurable_const,measurable_const,measurable_const,measurable_const,
    measurable_const,measurable_const,measurable_const,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact actualOldRegisteredFineChordMeasurable432 S step c v U Ubar V Q R hU
  · exact actualOldRegisteredNoiseChordMeasurable432 S step c v U Ubar V Q R hV hQ
  · exact actualOldRegisteredCoarseChordMeasurable432 S step c v U Ubar V Q R hV
  · exact actualOldRegisteredFineMaskMeasurableSet432 S step c v U Ubar V Q R hU
  · exact actualOldRegisteredCoarseMaskMeasurableSet432 S step c v U Ubar V Q R hV
  · exact actualOldRegisteredFineCoordMeasurable432 S step c v U Ubar V Q R hU
  · exact actualOldRegisteredNoiseCoordMeasurable432 S step c v U Ubar V Q R hV hQ
  · exact actualOldRegisteredCoarseCoordMeasurable432 S step c v U Ubar V Q R hV
  · exact actualOldRegisteredMEntryMeasurable432 S step c v U Ubar V Q R hB hV
  · exact actualOldRegisteredNEntryMeasurable432 S step c v U Ubar V Q R hV

include hU hB hV hQ in
theorem actualOldRegisteredRawValueBorel432 (r:ActualEnergyOccurrence851.RawRow (RegisteredFace n) (RegisteredBond m) (RegisteredFace m) (RegisteredComplement m)):
    Measurable (fun z=>ActualEnergyOccurrence851.rawValue (D z) r):=
  actualRowsRawValueBorel432 (fun z:Z=>(registeredOrdinaryInput S step c v (U z) (Ubar z) (V z) (Q z) R).eval) (actualOldRegisteredRowsFieldsBorel432 S step c v U Ubar V Q R hU hB hV hQ) r

#print axioms actualOldRegisteredRowsFieldsBorel432
#print axioms actualOldRegisteredRawValueBorel432

end
end Step17Source.Occupied.HardTwo
