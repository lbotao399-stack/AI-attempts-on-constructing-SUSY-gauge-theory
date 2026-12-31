import Step05ActualFirstHeldRawTaggedPhysicalBank432
import Step05ActualFirstHeldMandatoryValues432
import Step05ActualFirstOriginalPhysicalPrRoster432

/-! Literal mandatory Pr (five original physical cases) evaluated on
the very same original full chart A, used-completed draw, actual raw
tagged all-channel field, old selected K supports and coverage.
No independent fitted coordinates or callback for the chart. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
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

def actualFirstHeldFullRawTaggedInput432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ)(z:I→ℝ):
    ActualFirstSignedChannel432→X :=
  actualFirstRawTaggedAllChannelInput432 N M L J cutN A.cut cutOut
    T hL hNM axialDecode member decode δF δQ Cn hard soft step v
    (actualNativeFieldToPaper (N*2) A.cut
      (actualHeldNativeField A.w A.rows (Real.sqrt A.y)⁻¹ A.Ubar A.UF A.frozen z))
    (actualNativeFieldToPaper (N*2) A.cut A.Ubar)
    (actualNativeFieldToPaper M cutOut W) a b hδ rad

theorem actualFirstHeldFullRawTaggedInput_used432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ)(z:A.used→ℝ):
    actualFirstHeldFullRawTaggedInput432 A L J cutN cutOut T hL hNM
      axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad
      (actualHeldCompletion A.used z A.unused)=
    actualFirstHeldRawTaggedInput432 A L J cutN cutOut T hL hNM
      axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad z:=rfl

def actualFirstHeldUsedOriginalPr432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ)
    (regular:Finset (Link (N*2).val))(Sf:Finset F)(Sn:Finset B)
    (selectedK:Finset KL)(originalSupport:KL→Finset (NativeSite (N*2).val))
    (χ:ℝ→ℝ)(δ W0:ℝ)
    (chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ)(z:A.used→ℝ):
    ActualFirstOriginalPhysicalPr432 N F B regular→ℂ :=
  actualFirstOriginalHeldPrValue432 N M A.w A.rows (Real.sqrt A.y)⁻¹
    (fun zz=>actualFirstHeldFullRawTaggedInput432 A L J cutN cutOut T hL hNM
      axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad zz
      actualFirstIdentityChannel432)
    regular Sf Sn selectedK originalSupport χ δ W0 chart haarExtension
    (actualHeldCompletion A.used z A.unused)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldFullRawTaggedInput_used432
