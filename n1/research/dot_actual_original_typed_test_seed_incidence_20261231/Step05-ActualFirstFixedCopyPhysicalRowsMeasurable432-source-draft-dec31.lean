import ActualOldRegisteredPhysicalRowsMeasurable432
import ActualOldRegisteredSixPhysicalEnergiesMeasurable432
import ActualPhysicalRowMatrixRegistration432

/-! Actual first compound registered physical Input measurability,
fixed held Ubar and W, moving raw U/Q. Only raw fine physical ell,
fine plaquette, noise and retained fine selector vary in Z. The
actual M/N/coarse/carry are fixed, not replaced by flat values. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualPhysicalRowsBuild851
  ActualPhysicalFlatSymbolEntry851 ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualRepairReferenceMeasurable851
open Set MeasureTheory scoped BigOperators Matrix
variable {Z:Type*}[MeasurableSpace Z]
variable (N M:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
  (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)
  (cutFine:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
  (U:Z→Config (N*2).val)(Ubar:Config (N*2).val)(W:Config M.val)
  (Q:Z→Config M.val)(R:ℕ)
variable (hU:Measurable U)(hQ:Measurable Q)
local notation "X" => fun z=>registeredFirstInput N M hard soft step v cutFine cutN (U z) Ubar W (Q z) R
local notation "D" => fun z=>(X z).eval
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M

include hU in
theorem actualFirstRegisteredFineChordMeasurable432(p:F):
    Measurable (fun z=>(D z).r p):=
  (chordContinuous.comp (actualOldPlaquetteGroupContinuous432 p.1
    (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))).measurable.comp hU

include hQ in
theorem actualFirstRegisteredNoiseGroupMeasurable432(b:B):
    Measurable (fun z=>(X z).noiseGroup b):=
  measurable_const.mul (((measurable_pi_apply b).comp hQ).inv)

include hQ in
theorem actualFirstRegisteredNoiseChordMeasurable432(b:B):
    Measurable (fun z=>(D z).n b):=
  chordContinuous.measurable.comp
    (actualFirstRegisteredNoiseGroupMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hQ b)

include hU in
theorem actualFirstRegisteredFineMaskMeasurable432(p:F):
    MeasurableSet {z:Z|(D z).mask p=true}:=
  actualOldRetainedSetMeasurable432 (fun z=>(D z).r) registeredFaceDistance v.t v.rsel
    (actualFirstRegisteredFineChordMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hU) p

include hU in
theorem actualFirstRegisteredFineCoordMeasurable432(p:FC F):
    Measurable (fun z=>(D z).fine p):=by
  classical
  have hk:∀q:F×Fin 3,Measurable (fun z=>faceK (U z) q.1.1
      (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2):=fun q=>
    ((actualOldPhysicalCurvatureContinuous432 q.2).comp
      (actualOldPlaquetteGroupContinuous432 q.1.1 _ _)).measurable.comp hU
  by_cases h:p.2.1=0
  · simp only [Input.eval,physicalRows,registeredFirstInput,h,if_true]
    exact measurable_const.mul (hk (p.1,p.2.2))
  · simp only [Input.eval,physicalRows,registeredFirstInput,h,if_false,Matrix.mulVec,dotProduct]
    apply Finset.measurable_sum _
    intro q _
    exact ((actualOldCanonicalGaugeCoeffContinuous432 _ R _ _ _ _ _ _).measurable.comp hU).mul (hk q)

include hQ in
theorem actualFirstRegisteredNoiseCoordMeasurable432(p:BC B):
    Measurable (fun z=>(D z).noise p):=
  measurable_const.mul ((actualOldPhysicalCurvatureContinuous432 p.2).measurable.comp
    (actualFirstRegisteredNoiseGroupMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hQ p.1))

theorem actualFirstRegisteredCoarseCoordMeasurable432(p:CC C):
    Measurable (fun z=>(D z).coarse p):=measurable_const

theorem actualFirstRegisteredCarryMeasurable432(p:CC C):
    Measurable (fun z=>carry (D z) p):=measurable_const

theorem actualFirstRegisteredMEntryMeasurable432(a:InputRow F B)(b:CC C):
    Measurable (fun z=>(D z).M a b):=measurable_const

theorem actualFirstRegisteredNEntryMeasurable432(a:K)(b:CC C):
    Measurable (fun z=>(D z).N a b):=measurable_const

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredFineCoordMeasurable432
