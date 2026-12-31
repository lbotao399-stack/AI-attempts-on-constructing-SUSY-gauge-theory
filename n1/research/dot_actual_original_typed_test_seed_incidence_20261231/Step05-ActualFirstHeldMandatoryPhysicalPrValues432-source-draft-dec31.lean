import Step05ActualFirstHeldFullPrReentry432
import Step05ActualFirstHeldCopiedDeterminant432

/-! First actual held V0 binds the literal original Pr roster and
raw Q/H1, plus actual fixed copied determinant. The sole remaining
chart alignment is actual original A rows/windows, copied D input
and exact signed physical selectors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
variable {N M:ℕ+}{I P KL Seed:Type}[Fintype I][DecidableEq I][Fintype Seed]
  [Fintype P][Nonempty P][DecidableEq P]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
local notation "R" => AffineSlot F B ActualFirstSignedChannel432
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


def actualFirstHeldMandatoryPhysicalPrValues432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(rad:ℕ)
    (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)
      (H:=ActualFirstSignedChannel432)(Z:=A.used→ℝ))
    (sg:ℂ)(regular:Finset (Link (N*2).val))(Sf:Finset F)(Sn:Finset B)
    (selectedK:Finset KL)(originalSupport:KL→Finset (NativeSite (N*2).val))
    (χ:ℝ→ℝ)(δ W0:ℝ)
    (chart haarExtension:Link (N*2).val→(Fin 3→ℝ)→ℝ):
    ActualOwnerValues (Z:=A.used→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
      (A:=InputRow F B)(H:=ActualFirstSignedChannel432)(De:=FineLink N)
      (Tag:=ActualReferenceTag M)(Pr:=ActualFirstOriginalPhysicalPr432 N F B regular) :=
  actualFirstHeldMandatoryValues432 A L
    (actualFirstHeldRawTaggedInput432 A L J cutN cutOut T hL hNM
      axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad)
    D sg (actualFirstHeldRawTaggedLikelihood432 A L J cutN T hL hNM
      axialDecode member decode δF δQ Cn a b)
    (actualFirstHeldUsedOriginalPr432 A L J cutN cutOut T hL hNM
      axialDecode member decode δF δQ Cn hard soft step v W a b hδ rad
      regular Sf Sn selectedK originalSupport χ δ W0 chart haarExtension)

end Step17Source.Occupied.Marked
