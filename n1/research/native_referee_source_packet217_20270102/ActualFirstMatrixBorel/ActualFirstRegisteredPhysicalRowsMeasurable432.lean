import ActualFirstRegisteredMatrixBorel432
import ActualOldOriginalSixRowsFieldsBorel432
import Mathlib.Tactic.FunProp

/-! Exact original registeredFirstInput.eval coordinate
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
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
variable (v:ActualPhysicalRowScalars)(cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (U Ubar:Z → Config (N*2).val)(V Q:Z → Config M.val)(R:ℕ)
variable (hU:Measurable U)(hB:Measurable Ubar)(hV:Measurable V)(hQ:Measurable Q)
local notation "X" => fun z=>registeredFirstInput N M h s step v cutFine cutN (U z) (Ubar z) (V z) (Q z) R
local notation "D" => fun z=>(X z).eval

theorem actualFirstOrdinaryChordContinuous432:Continuous chord:=by
  unfold chord traceReal fundamental ActualSU2HaarU01.mat
  fun_prop

theorem actualFirstPhysicalCurvatureContinuous432(a:Fin 3):
    Continuous (fun u:SU2=>curvature u a):=by
  unfold curvature colorCoeff traceReal Matrix.trace fundamental ActualSU2HaarU01.mat
  fun_prop

theorem actualFirstPlaquetteGroupContinuous432 {k:ℕ}[NeZero k](x:Site k)(μ ν:Fin 4):
    Continuous (fun U:Config k=>plaquetteGroup U x μ ν):=by
  unfold plaquetteGroup
  fun_prop

include hU in
theorem actualFirstRegisteredFineChordMeasurable432(p:RegisteredFace (N*2).val):
    Measurable (fun z=>(D z).r p):=
  (actualFirstOrdinaryChordContinuous432.comp (actualFirstPlaquetteGroupContinuous432 p.1
    (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))).measurable.comp hU

include hV in
theorem actualFirstRegisteredCoarseChordMeasurable432(p:RegisteredFace M.val):
    Measurable (fun z=>(D z).rc p):=
  (actualFirstOrdinaryChordContinuous432.comp (actualFirstPlaquetteGroupContinuous432 p.1
    (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))).measurable.comp hV

include hV hQ in
theorem actualFirstRegisteredNoiseGroupMeasurable432(b:RegisteredBond M.val):
    Measurable (fun z=>(X z).noiseGroup b):=
  ((measurable_pi_apply b).comp hV).mul
    (((measurable_pi_apply b).comp hQ).inv)

include hV hQ in
theorem actualFirstRegisteredNoiseChordMeasurable432(b:RegisteredBond M.val):
    Measurable (fun z=>(D z).n b):=
  actualFirstOrdinaryChordContinuous432.measurable.comp
    (actualFirstRegisteredNoiseGroupMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hV hQ b)

theorem actualFirstRetainedSetMeasurable432 {A:Type}[Fintype A]
    (r:Z→A→ℝ)(d:A→A→ℝ)(t s:ℝ)(hr:∀a,Measurable (fun z=>r z a))(p:A):
    MeasurableSet {z:Z|retained t s d (r z) p=true}:=by
  have hs:{z:Z|retained t s d (r z) p=true}=
    ⋂a:A,{z:Z|r z a≤t*Real.exp (d p a/s)}:=by
    ext z;simp [retained_iff]
  rw [hs]
  exact MeasurableSet.iInter (fun a=>measurableSet_le (hr a) measurable_const)

include hU in
theorem actualFirstRegisteredFineMaskMeasurableSet432(p:RegisteredFace (N*2).val):
    MeasurableSet {z:Z|(D z).mask p=true}:=
  actualFirstRetainedSetMeasurable432 (fun z=>(D z).r) registeredFaceDistance v.t v.rsel
    (actualFirstRegisteredFineChordMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hU) p

include hV in
theorem actualFirstRegisteredCoarseMaskMeasurableSet432(p:RegisteredFace M.val):
    MeasurableSet {z:Z|(D z).maskc p=true}:=
  actualFirstRetainedSetMeasurable432 (fun z=>(D z).rc) registeredFaceDistance v.tc v.rsel
    (actualFirstRegisteredCoarseChordMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hV) p

include hU in
theorem actualFirstRegisteredFineCoordMeasurable432(p:FC (RegisteredFace (N*2).val)):
    Measurable (fun z=>(D z).fine p):=by
  classical
  have hk:∀q:RegisteredFace (N*2).val×Fin 3,Measurable (fun z=>faceK (U z) q.1.1
      (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2):=fun q=>
    ((actualFirstPhysicalCurvatureContinuous432 q.2).comp
      (actualFirstPlaquetteGroupContinuous432 q.1.1 _ _)).measurable.comp hU
  by_cases hcase:p.2.1=0
  · simp only [Input.eval,physicalRows,registeredFirstInput,hcase,if_true]
    exact measurable_const.mul (hk (p.1,p.2.2))
  · simp only [Input.eval,physicalRows,registeredFirstInput,hcase,if_false,Matrix.mulVec,dotProduct]
    apply Finset.measurable_fun_sum _
    intro q _
    exact ((actualFirstCanonicalGaugeCoeffBorel432 _ R _ _ _ _ _ _).comp hU).mul (hk q)

include hV in
theorem actualFirstRegisteredCoarseCoordMeasurable432(p:CC (RegisteredFace M.val)):
    Measurable (fun z=>(D z).coarse p):=by
  classical
  have hk:∀q:RegisteredFace M.val×Fin 3,Measurable (fun z=>faceK (V z) q.1.1
      (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2):=fun q=>
    ((actualFirstPhysicalCurvatureContinuous432 q.2).comp
      (actualFirstPlaquetteGroupContinuous432 q.1.1 _ _)).measurable.comp hV
  by_cases hcase:p.2.1=0
  · simp only [Input.eval,physicalRows,registeredFirstInput,hcase,if_true]
    exact measurable_const.mul (hk (p.1,p.2.2))
  · simp only [Input.eval,physicalRows,registeredFirstInput,hcase,if_false,Matrix.mulVec,dotProduct]
    apply Finset.measurable_fun_sum _
    intro q _
    exact ((actualFirstRegisteredOutEllBorel432 actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) (R/(2*step.L)) _ q).comp hV).mul (hk q)

include hV hQ in
theorem actualFirstRegisteredNoiseCoordMeasurable432(p:BC (RegisteredBond M.val)):
    Measurable (fun z=>(D z).noise p):=by
  change Measurable (fun z=>Real.sqrt step.κ * curvature ((V z) p.1*((Q z) p.1)⁻¹) p.2)
  exact measurable_const.mul ((actualFirstPhysicalCurvatureContinuous432 p.2).measurable.comp
    (actualFirstRegisteredNoiseGroupMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hV hQ p.1))

include hB hV in
theorem actualFirstRegisteredMEntryMeasurable432
    (a:InputRow (RegisteredFace (N*2).val) (RegisteredBond M.val))(b:CC (RegisteredFace M.val)):
    Measurable (fun z=>(D z).M a b):=by
  cases a with
  | inl f=>
    exact (actualFirstRegisteredMfBorel432 N M h s step cutFine cutN R _ _ _ _ _ _).comp hB
  | inr q=>exact (actualFirstRegisteredMnBorel432 actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) (R/(2*step.L)) q b).comp hV

include hB hV in
theorem actualFirstRegisteredNEntryMeasurable432(a:RegisteredFirstComplement N M)(b:CC (RegisteredFace M.val)):
    Measurable (fun z=>(D z).N a b):=by
  cases a with
  | inl r=>exact (actualFirstRegisteredNhBorel432 N M h s step cutFine cutN R _ _ _ _ _ _).comp hB
  | inr r=>exact (actualFirstRegisteredNBorel432 actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s) (R/(2*step.L)) r b).comp hV


include hU hB hV hQ in
/-- The original registered input itself supplies all seventeen literal
primitive row field Borel hypotheses. Same U raw, Ubar copied, V and Q
on their actual physical path rosters. No independent numerical M or N. -/
theorem actualFirstRegisteredRowsFieldsBorel432:
    ActualRowsFieldsBorel432 (fun z:Z=>(registeredFirstInput N M h s step v cutFine cutN (U z) (Ubar z) (V z) (Q z) R).eval):=by
  refine ⟨measurable_const,measurable_const,measurable_const,measurable_const,
    measurable_const,measurable_const,measurable_const,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact actualFirstRegisteredFineChordMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hU
  · exact actualFirstRegisteredNoiseChordMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hV hQ
  · exact actualFirstRegisteredCoarseChordMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hV
  · exact actualFirstRegisteredFineMaskMeasurableSet432 N M h s step v cutFine cutN U Ubar V Q R hU
  · exact actualFirstRegisteredCoarseMaskMeasurableSet432 N M h s step v cutFine cutN U Ubar V Q R hV
  · exact actualFirstRegisteredFineCoordMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hU
  · exact actualFirstRegisteredNoiseCoordMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hV hQ
  · exact actualFirstRegisteredCoarseCoordMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hV
  · exact actualFirstRegisteredMEntryMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hB hV
  · exact actualFirstRegisteredNEntryMeasurable432 N M h s step v cutFine cutN U Ubar V Q R hB hV

include hU hB hV hQ in
theorem actualFirstRegisteredRawValueBorel432 (r:ActualEnergyOccurrence851.RawRow (RegisteredFace (N*2).val) (RegisteredBond M.val) (RegisteredFace M.val) (RegisteredFirstComplement N M)):
    Measurable (fun z=>ActualEnergyOccurrence851.rawValue (D z) r):=
  actualRowsRawValueBorel432 (fun z:Z=>(registeredFirstInput N M h s step v cutFine cutN (U z) (Ubar z) (V z) (Q z) R).eval) (actualFirstRegisteredRowsFieldsBorel432 N M h s step v cutFine cutN U Ubar V Q R hU hB hV hQ) r

#print axioms actualFirstRegisteredRowsFieldsBorel432
#print axioms actualFirstRegisteredRawValueBorel432

end
end Step17Source.Occupied.HardTwo

