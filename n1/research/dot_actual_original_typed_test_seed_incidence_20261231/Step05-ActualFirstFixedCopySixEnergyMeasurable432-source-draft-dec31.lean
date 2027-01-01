import Step05ActualFirstFixedCopyPhysicalRowsMeasurable432

/-! Exact actual first fixed-copy six energies measurable in the same held raw draw. -/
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

theorem actualFirstRegisteredPullMeasurable432(p:InputRow F B):
    Measurable (fun z=>pull (D z) p):=measurable_const

theorem actualFirstRegisteredCoarseEnergyMeasurable432(p:C):
    Measurable (fun z=>coarseEnergy (D z) p):=measurable_const

theorem actualFirstRegisteredComplementEnergyMeasurable432(p:K):
    Measurable (fun z=>complementEnergy (D z) p):=measurable_const

theorem actualFirstRegisteredDefectEnergyMeasurable432(p:C):
    Measurable (fun z=>defectEnergy (D z) p):=measurable_const

include hU in
theorem actualFirstRegisteredFineBaseMeasurable432(p:F):
    Measurable (fun z=>fineBase (D z) p):=by
  classical
  unfold fineBase
  apply Measurable.add
  · exact actualOldClipScalarMeasurable432 _ hard.cdfine v.bf v.t
      (actualFirstRegisteredFineChordMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hU p)
  · have hs:Measurable (fun z=>(∑a:Fin 3,((D z).fine (p,1,a))^2)/2):=
      (Finset.measurable_sum _ (fun a _=>(actualFirstRegisteredFineCoordMeasurable432
        N M hard soft step v cutFine cutN U Ubar W Q R hU (p,1,a)).pow 2)).div_const _
    exact hs.piecewise (actualFirstRegisteredFineMaskMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hU p)
      measurable_const

include hQ in
theorem actualFirstRegisteredNoiseBaseMeasurable432(p:B):
    Measurable (fun z=>noiseBase (D z) p):=
  (measurable_const.mul ((actualFirstRegisteredNoiseChordMeasurable432
    N M hard soft step v cutFine cutN U Ubar W Q R hQ p).pow 2)).div_const _

include hU in
theorem actualFirstRegisteredFineEnergyMeasurable432(p:F):
    Measurable (fun z=>fineEnergy (D z) p):=by
  unfold fineEnergy
  apply Measurable.add
  · apply Measurable.sub
    · exact actualFirstRegisteredFineBaseMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hU p
    · apply Finset.measurable_sum _;intro i _
      apply Finset.measurable_sum _;intro a _
      exact (actualFirstRegisteredPullMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R (.inl (p,i,a))).mul
        (actualFirstRegisteredFineCoordMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hU (p,i,a))
  · apply Measurable.div_const
    apply Finset.measurable_sum _;intro i _
    apply Finset.measurable_sum _;intro a _
    exact (actualFirstRegisteredPullMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R (.inl (p,i,a))).pow 2

include hQ in
theorem actualFirstRegisteredNoiseEnergyMeasurable432(p:B):
    Measurable (fun z=>noiseEnergy (D z) p):=by
  unfold noiseEnergy
  apply Measurable.add
  · apply Measurable.sub
    · exact actualFirstRegisteredNoiseBaseMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hQ p
    · apply Finset.measurable_sum _;intro a _
      exact (actualFirstRegisteredPullMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R (.inr (p,a))).mul
        (actualFirstRegisteredNoiseCoordMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hQ (p,a))
  · apply Measurable.div_const
    apply Finset.measurable_sum _;intro a _
    exact (actualFirstRegisteredPullMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R (.inr (p,a))).pow 2

include hU hQ in
theorem actualFirstRegisteredEAllMeasurable432(p:InputRow F B):
    Measurable (fun z=>eAll (D z) p):=by
  cases p with
  | inl p=>exact actualFirstRegisteredFineCoordMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hU p
  | inr p=>exact actualFirstRegisteredNoiseCoordMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hQ p

include hU hQ in
theorem actualFirstRegisteredMismatchEnergyMeasurable432(p:C):
    Measurable (fun z=>mismatchEnergy (D z) p):=by
  unfold mismatchEnergy Matrix.mulVec dotProduct
  apply Finset.measurable_sum _;intro i _
  apply Finset.measurable_sum _;intro a _
  apply (actualFirstRegisteredCarryMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R (p,i,a)).mul
  apply Measurable.sub
  · apply Finset.measurable_sum _;intro q _
    exact (actualFirstRegisteredMEntryMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R q (p,i,a)).mul
      (actualFirstRegisteredEAllMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R hU hQ q)
  · exact actualFirstRegisteredCoarseCoordMeasurable432 N M hard soft step v cutFine cutN U Ubar W Q R (p,i,a)

end Step17Source.Occupied.HardTwo
