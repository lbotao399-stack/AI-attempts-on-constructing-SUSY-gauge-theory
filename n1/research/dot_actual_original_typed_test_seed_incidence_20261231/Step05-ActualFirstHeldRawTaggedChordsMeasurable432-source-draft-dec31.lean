import Step05ActualFirstHeldPhysicalChartMeasurable432

/-! Exact original actual first raw tag fine/noise chord field Borel. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualSixPhysicalRows851 XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
open MeasureTheory
variable {N M:ℕ+}{I R P:Type}[Fintype I][DecidableEq I][Fintype R]
  [Fintype P][Nonempty P][DecidableEq P]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L J:ℕ)(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=P))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→P×FrameOrder)
variable (member:Link M.val→TagB→P)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)


local notation "G" => actualFirstRawMIDTaggedGeometry432 N M L J T hL hNM
  axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)
variable (hUnique:∀(y:Site M.val)(U:Config N.val),rawSiteOK432 G U y→∀f:P→SU2,
  (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)


variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
  (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)
  (W:Config M.val)(rad:ℕ)(h:ActualFirstSignedChannel432)
local notation "RawX" => fun z=>actualFirstHeldRawTaggedInput432 A L J cutN cutOut T hL hNM
  axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad z h

include hUnique in
theorem actualFirstHeldRawTaggedChordsMeasurable432:
    (∀p:F,Measurable (fun z:A.used→ℝ=>chord ((RawX z).fineGroup p))) ∧
    (∀p:B,Measurable (fun z:A.used→ℝ=>chord ((RawX z).noiseGroup p))) := by
  let Uf:=fun z:A.used→ℝ=>actualFirstSignedFineNativeField432 N A.cut (cutN+1) h (A.rawNative z)
  let Ub:=actualFirstSignedFineNativeField432 N A.cut (cutN+1) h A.Ubar
  let Wc:=actualOldOrdinarySignedNativeField432 M cutOut W h
  let Qc:=fun z:A.used→ℝ=>actualOldOrdinarySignedNativeField432 M cutOut
    (actualFirstRawTaggedNoise432 N M L J cutN T hL hNM
      axialDecode member decode δF δQ Cn (A.rawFine z) a b hδ) h
  have hu:Measurable Uf:=(actualFirstSignedFineNativeFieldContinuous432 N A.cut (cutN+1) h).measurable.comp
    (actualFirstHeldRawNativeMeasurable432 A)
  have hq:Measurable Qc:=(actualOldSignedNativeFieldContinuous432 M cutOut h).measurable.comp
    (actualFirstHeldRawTaggedQMeasurable432 A L J cutN T hL hNM
      axialDecode member decode δF δQ Cn a b hδ hUnique)
  have hx:RawX=(fun z=>registeredFirstInput N M hard soft step v A.cut cutN
    (Uf z) Ub Wc (Qc z) rad):=by
    funext z
    unfold actualFirstHeldRawTaggedInput432 actualFirstRawTaggedAllChannelInput432
      actualFirstSignedFineNativeField432
    simp [Uf,Ub,Wc,Qc,ActualFirstHeldPhysicalCoordinates.rawFine,
      actualFirstNativePaperRoundtrip432]
  simp only [hx]
  exact ⟨actualFirstRegisteredFineChordMeasurable432 N M hard soft step v A.cut cutN Uf Ub Wc Qc rad hu,
    actualFirstRegisteredNoiseChordMeasurable432 N M hard soft step v A.cut cutN Uf Ub Wc Qc rad hq⟩

end Step17Source.Occupied.Marked
