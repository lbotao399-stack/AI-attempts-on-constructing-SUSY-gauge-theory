import Step05ActualFirstSelectedRepairAndClipBorel432
import Step05ActualFirstRawPhysicalMarkerBorel432
import B7ActualFirstCorrectedSelectedHeldWickSource432

/-! Genuine first hard-two corrected pair Borel. Both actual
physical hard half-links are read before MID, original raw column X
kept, common-tree W for compatible KT, Vstar independent P1, one
coarse Us. Same original ξ frames and finite ordered fit schedule. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairScheduleMeasurable851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualCommonTreeGauge851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851 MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstNativeHardMID432 (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (U:Config (N*2).val):Config N.val:=
  sourceConfig N cutN (Paper.fermionLinks (actualNativeFieldToPaper (N*2) cutF U))

theorem actualFirstNativeHardMIDBorel432 (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (U:Z→Config (N*2).val)(hU:Measurable U):
    Measurable (fun z=>actualFirstNativeHardMID432 cutF cutN (U z)):=by
  apply measurable_pi_lambda _
  intro e
  unfold actualFirstNativeHardMID432 sourceConfig Paper.fermionLinks
  apply HeldHaar.sourceLink_continuous.measurable.comp
  exact (actualFirstRawNativePaperLinkBorel432 cutF U hU _).mul
    (actualFirstRawNativePaperLinkBorel432 cutF U hU _)

theorem actualFirstCommonUndoTreeBorel432
    (U:Z→Config N.val)(hU:Measurable U)(F:CommonForest N.val):
    Measurable (fun z x=>undoTree (U z) F x):=by
  apply measurable_pi_lambda _
  intro x
  exact (actualFirstSignedTransportBorel432 U hU (F.root x) (F.route x)).inv

theorem actualFirstRelativeTreeBorel432
    (U V:Z→Config N.val)(hU:Measurable U)(hV:Measurable V)(F:CommonForest N.val):
    Measurable (fun z x=>relTree (U z) (V z) F x):=by
  apply measurable_pi_lambda _
  intro x
  exact ((measurable_pi_apply x).comp (actualFirstCommonUndoTreeBorel432 U hU F)).mul
    (((measurable_pi_apply x).comp (actualFirstCommonUndoTreeBorel432 V hV F)).inv)

theorem actualFirstCommonFineBorel432 (L:ℕ)(W:Z→Config M.val)(U V:Z→Config N.val)
    (hW:Measurable W)(hU:Measurable U)(hV:Measurable V)(F:CommonForest N.val)
    (d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    Measurable (fun z=>commonFine L (W z) (U z) (V z) F d0 χ):=by
  exact gaugeFrameJointMeasurable.comp
    ((actualFirstRelativeTreeBorel432 U V hU hV F).prodMk
      (actualFirstRepairedFineBorel432 L W V (fun z=>undoTree (V z) F) hW hV
        (actualFirstCommonUndoTreeBorel432 V hV F) d0 χ hχ))

theorem actualFirstRawColumnBorel432 (L:ℕ)(W:Z→Config M.val)(U:Z→Config N.val)
    (hW:Measurable W)(hU:Measurable U)(F:CommonForest N.val)
    (d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    Measurable (fun z=>rawColumn L (W z) (U z) F d0 χ):=
  actualFirstRepairedFineBorel432 L W U (fun z=>undoTree (U z) F) hW hU
    (actualFirstCommonUndoTreeBorel432 U hU F) d0 χ hχ

theorem actualFirstCorrectedSameRawPairJointBorel432 {CF CC:Type}
    (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (raw:Z→Config (N*2).val)(coarse:Z→Config M.val)(hraw:Measurable raw)(hcoarse:Measurable coarse)
    (gf:Z→Site (N*2).val→SU2)(gc:Z→Site M.val→SU2)(hgf:Measurable gf)(hgc:Measurable gc)
    (Cfine:CellComplex (n:=(N*2).val)(Cell:=CF))(Ccoarse:CellComplex (n:=M.val)(Cell:=CC))
    (aF aC:ℝ)(RF RC:ℕ→ℝ)(rankF:CF→ℕ)(rankC:CC→ℕ)
    (netF:CF→List (Site (N*2).val→SU2))(netC:CC→List (Site M.val→SU2))(KF KC:ℕ)
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    let Vraw:=fun z=>actualFirstNativeHardMID432 cutF cutN (raw z)
    let UfineStar:=fun z=>actualOccupiedReferenceField (raw z) (gf z) Cfine aF
      (scheduleFrames Cfine (gaugeFrame (gf z) (raw z)) aF RF rankF netF KF)
    let Vstar:=fun z=>actualFirstNativeHardMID432 cutF cutN (UfineStar z)
    let Us:=fun z=>actualOccupiedReferenceField (coarse z) (gc z) Ccoarse aC
      (scheduleFrames Ccoarse (gaugeFrame (gc z) (coarse z)) aC RC rankC netC KC)
    Measurable Vraw ∧ Measurable Vstar ∧ Measurable Us ∧
      Measurable (fun z=>rawColumn L (Us z) (Vraw z) F d0 χ) ∧
      Measurable (fun z=>commonFine L (Us z) (Vraw z) (Vstar z) F d0 χ) ∧
      Measurable (fun z x=>relTree (Vraw z) (Vstar z) F x):=by
  intro Vraw UfineStar Vstar Us
  have hVr:=actualFirstNativeHardMIDBorel432 cutF cutN raw hraw
  have hFs:=actualFirstSelectedRepairBorel432 Cfine aF RF rankF netF KF raw hraw gf hgf
  have hVs:=actualFirstNativeHardMIDBorel432 cutF cutN UfineStar hFs
  have hUs:=actualFirstSelectedRepairBorel432 Ccoarse aC RC rankC netC KC coarse hcoarse gc hgc
  exact ⟨hVr,hVs,hUs,actualFirstRawColumnBorel432 L Us Vraw hUs hVr F d0 χ hχ,
    actualFirstCommonFineBorel432 L Us Vraw Vstar hUs hVr hVs F d0 χ hχ,
    actualFirstRelativeTreeBorel432 Vraw Vstar hVr hVs F⟩
end
end Step17Source.Occupied.Marked
