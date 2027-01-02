import ActualFirstNativeRawTaggedAllChannelInput432
import ActualFirstRegisteredPhysicalRowsMeasurable432
import ActualFirstRawMIDFromNativeMeasurable432
/-! Literal original first all H signed raw input bank, with one actual
positive Q from the same shared first protected site table and tags.
Same actual raw U, copied Ubar and coarse W; every signed channel
uses their true signed physical pullback. No reselected Q per H. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualSixPhysicalRows851
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable (N M:ℕ+)(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
variable (v:ActualPhysicalRowScalars)
variable {Z:Type}[MeasurableSpace Z]
variable (U:Z→Paper.GaugeField (N*2))(Ubar:Paper.GaugeField (N*2))(W:Paper.GaugeField M)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(R:ℕ)
local notation "Geom" => actualOldNativeRawSharedSiteGeometry432 (step:=step) (hNM:=hNM) T
  axialDecode member decode δF δQ Cn

/-- Literal all-H original first input on one actual raw/copy/coarse draw.
The only moving group maps are the native same drawn raw field and
actual positive MID predictor (subsequently transported to every H). -/
theorem actualFirstNativeRawTaggedAllChannelRowsBorel432
    (h:ActualFirstSignedChannel432)
    (hU:Measurable (fun z=>sourceConfig (N*2) cutF (U z)))
    (hQ:Measurable (fun Umid:Config N.val=>rawPredictor432 Geom Umid a b hδ)):
    ActualRowsFieldsBorel432 (fun z:Z=>
      (actualFirstNativeRawTaggedAllChannelInput432 N M step hNM cutF cutN cutOut T
        axialDecode member decode δF δQ Cn hard soft v (U z) Ubar W a b hδ R h).eval):=by
  unfold actualFirstNativeRawTaggedAllChannelInput432
  have hmid:=actualFirstRawMIDFromNativeMeasurable432 N cutF cutN U hU
  have hQphys:Measurable (fun z=>actualFirstNativeRawTaggedNoise432 N M step hNM cutN T
      axialDecode member decode δF δQ Cn (U z) a b hδ):=hQ.comp hmid
  exact actualFirstRegisteredRowsFieldsBorel432 N M hard soft step v cutF cutN
    (fun z=>sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h (cutN+1) (U z)))
    (fun _=>sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h (cutN+1) Ubar))
    (fun _=>actualOldNativeSignedPhysicalField432 h (sourceConfig M cutOut W))
    (fun z=>actualOldNativeSignedPhysicalField432 h (actualFirstNativeRawTaggedNoise432 N M step hNM cutN T
      axialDecode member decode δF δQ Cn (U z) a b hδ)) R
    (actualFirstSignedFineFromNativeMeasurable432 N cutF h (cutN+1) U hU)
    measurable_const measurable_const (actualFirstCoarseSignedFieldMeasurable432 h _ hQphys)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedAllChannelRowsBorel432

