import Step05ActualFirstHeldRawTaggedChordsMeasurable432

/-! Literal first used original physical Pr measurable, no abstract profile callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualSixPhysicalRows851 XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
open MeasureTheory
variable {N M:ℕ+}{I R P KL:Type}[Fintype I][DecidableEq I][Fintype R]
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
  (W:Config M.val)(rad:ℕ)
local notation "RawX" => fun z=>actualFirstHeldRawTaggedInput432 A L J cutN cutOut T hL hNM
  axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad z actualFirstIdentityChannel432

variable (regular:Finset (Link (N*2).val))(Sf:Finset F)(Sn:Finset B)
variable (selectedK:Finset KL)(originalSupport:KL→Finset (NativeSite (N*2).val))
variable (χ:ℝ→ℝ)(δ W0:ℝ)(hχ:Measurable χ)
variable (chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ)
variable (hchart:∀e,Measurable (chart e))(hhaar:∀e,Measurable (haarExtension e))

include hUnique hχ hchart hhaar in
theorem actualFirstHeldUsedOriginalPrMeasurable432
    (p:ActualFirstOriginalPhysicalPr432 N F B regular):
    Measurable (fun z:A.used→ℝ=>actualFirstHeldUsedOriginalPr432 A L J cutN cutOut
      T hL hNM axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad
      regular Sf Sn selectedK originalSupport χ δ W0 chart haarExtension z p):=by
  have hh:=actualFirstHeldRawTaggedChordsMeasurable432 A L J cutN cutOut T hL hNM
    axialDecode member decode δF δQ Cn a b hδ hUnique hard soft step v W rad
    actualFirstIdentityChannel432
  have hshape:∀p:F,∃s:Finset(NativeSite (N*2).val),∀z:A.used→ℝ,
      actualOriginalFineFaceIncident (RawX z) p=s :=by
    intro p
    exact ⟨actualOriginalFineFaceIncident (RawX 0) p,fun _=>rfl⟩
  have hsource:=actualFirstHeldPrNumericalMeasurable432
    RawX v.t (fun _=>rfl) χ hχ δ W0 regular Sf Sn selectedK originalSupport
    (fun z e=>actualHeldBroadChartValue432 A.w A.rows (Real.sqrt A.y)⁻¹ chart
      (actualHeldCompletion A.used z A.unused) e.1)
    (fun z e=>actualHeldBroadChartValue432 A.w A.rows (Real.sqrt A.y)⁻¹ haarExtension
      (actualHeldCompletion A.used z A.unused) e.1*
      actualHeldRegularHaarRatio432 A.w A.rows (Real.sqrt A.y)⁻¹
        (actualHeldCompletion A.used z A.unused) e.1)
    (fun e=>actualFirstHeldBroadChartMeasurable432 A chart hchart e.1)
    (fun e=>actualFirstHeldHaarProtectedMeasurable432 A haarExtension hhaar e.1)
    hh.1 hh.2 hshape p
  unfold actualFirstHeldUsedOriginalPr432 actualFirstOriginalHeldPrValue432
  simp only [actualFirstHeldFullRawTaggedInput_used432,actualFirstRawDefaultValue432]
  exact hsource

end Step17Source.Occupied.Marked
