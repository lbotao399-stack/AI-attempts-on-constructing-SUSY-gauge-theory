import ActualOldRegisteredSixPhysicalEnergiesMeasurable432
import ActualOldReverseHeldRawPredictorMeasurable432

/-! Direct actual old held/raw tagged numerical Input six
physical rows measurable in the SAME Used chart. Signed
stored map is literal permutation/inversion at same cut,
not an independently sampled field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualPhysicalRowPriceBinding851
  ActualSixPhysicalRows851 ActualOldReverseRawTaggedPredictor432
open MeasureTheory
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "R" => ActualOldAllChannelInputRow432 N M

theorem actualOldSignedNativeFieldLink432 (K:ℕ+)(cut:Paper.Lattice K)
    (h:H)(U:Config K.val)(e:Link K.val):
    actualOldOrdinarySignedNativeField432 K cut U h e=
      if h.2 e.2 then U (actualOldOrdinarySignedNativeStored432 cut h e)
      else (U (actualOldOrdinarySignedNativeStored432 cut h e))⁻¹:=by
  let m:=HeldHaar.ownerSourceMulEquiv
  have hm:∀u:SU2,sourceLink (HeldHaar.ownerLink u)=u:=m.right_inv
  by_cases hs:h.2 e.2
  · simp [actualOldOrdinarySignedNativeField432,sourceConfig,
      actualFirstSignedMidPullFieldAt432,actualNativeFieldToPaper,
      actualOldOrdinarySignedNativeStored432,hs,hm]
  · simp [actualOldOrdinarySignedNativeField432,sourceConfig,
      actualFirstSignedMidPullFieldAt432,actualNativeFieldToPaper,
      actualOldOrdinarySignedNativeStored432,hs,←m.map_inv,hm]

theorem actualOldSignedNativeFieldContinuous432(K:ℕ+)(cut:Paper.Lattice K)(h:H):
    Continuous (fun U:Config K.val=>actualOldOrdinarySignedNativeField432 K cut U h):=by
  apply continuous_pi;intro e
  simp only [actualOldSignedNativeFieldLink432]
  by_cases hs:h.2 e.2
  · simpa [hs] using continuous_apply (actualOldOrdinarySignedNativeStored432 cut h e)
  · simpa [hs] using (continuous_apply (actualOldOrdinarySignedNativeStored432 cut h e)).inv

variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (A0:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)
variable (hUnique:∀(y:Site M.val)(U:Config N.val),rawSiteOK432 G U y→∀f:Patch→SU2,
      (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
variable (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (V:Config M.val)(cutC:Paper.Lattice M)(cut:ℕ)(h:H)
local notation "X" => fun z=>actualOldReverseHeldTaggedMovingInput432 G A0 a b hδ
    steps step row v V cutC cut z h
local notation "D" => fun z=>(X z).eval

include hUnique in
theorem actualOldReverseHeldTaggedSixEnergyMeasurable432:
    (∀p,Measurable (fun z:A0.used→ℝ=>fineEnergy (D z) p)) ∧
    (∀p,Measurable (fun z:A0.used→ℝ=>noiseEnergy (D z) p)) ∧
    (∀p,Measurable (fun z:A0.used→ℝ=>coarseEnergy (D z) p)) ∧
    (∀p,Measurable (fun z:A0.used→ℝ=>mismatchEnergy (D z) p)) ∧
    (∀p,Measurable (fun z:A0.used→ℝ=>complementEnergy (D z) p)) ∧
    (∀p,Measurable (fun z:A0.used→ℝ=>defectEnergy (D z) p)):=by
  let U0:=fun z:A0.used→ℝ=>actualOldOrdinarySignedNativeField432 N A0.cut (A0.rawNative z) h
  let Ub:=fun _ :A0.used→ℝ=>actualOldOrdinarySignedNativeField432 N A0.cut A0.Ubar h
  let V0:=fun _ :A0.used→ℝ=>actualOldOrdinarySignedNativeField432 M cutC V h
  let Q0:=fun z:A0.used→ℝ=>actualOldOrdinarySignedNativeField432 M cutC
    (actualOldReverseHeldRawQ432 G A0 a b hδ z) h
  have hu:Measurable U0:=(actualOldSignedNativeFieldContinuous432 N A0.cut h).measurable.comp
    (actualOldHeldRawNativeMeasurable432 A0)
  have hb:Measurable Ub:=measurable_const
  have hv:Measurable V0:=measurable_const
  have hq:Measurable Q0:=(actualOldSignedNativeFieldContinuous432 M cutC h).measurable.comp
    (actualOldReverseHeldTaggedRawQMeasurable432 A0 G a b hδ hUnique)
  let S:=actualOldDiagonalHistory432 steps
  exact ⟨actualOldRegisteredFineEnergyMeasurable432 S step row v U0 Ub V0 Q0 cut hu hb hv,
    actualOldRegisteredNoiseEnergyMeasurable432 S step row v U0 Ub V0 Q0 cut hb hv hq,
    actualOldRegisteredCoarseEnergyMeasurable432 S step row v U0 Ub V0 Q0 cut hv,
    actualOldRegisteredMismatchEnergyMeasurable432 S step row v U0 Ub V0 Q0 cut hu hb hv hq,
    actualOldRegisteredComplementEnergyMeasurable432 S step row v U0 Ub V0 Q0 cut hv,
    actualOldRegisteredDefectEnergyMeasurable432 S step row v U0 Ub V0 Q0 cut hb hv⟩

end
end Step17Source.Occupied.Marked
