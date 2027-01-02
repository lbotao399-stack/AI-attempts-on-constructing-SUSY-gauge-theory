import Step05ActualFirstRawMIDTaggedPredictor432
import Step05ActualFirstRawTaggedAllChannelInput432
import Step05ActualFirstHeldRawTaggedPhysicalBank432
import Step05ActualFirstOriginalPhysicalPrRoster432
import ActualFirstSeedSitesShapeAgreement432
import Step05ActualNativeCanonicalRectangle432
import OriginalActualInnerOwnerRefinement851

/-! Actual raw input is independent of the copied measured z/order
decorations on the same physical patch and exact tags. The same
A/Used/copy derivative and physical owner mask remain unchanged.
Source-only candidate. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(cutN:Paper.Lattice N)(cutF:Paper.Lattice(N*2))(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (ord:Site M.val→FrameOrder)(frm:Site M.val→FrameVec I)
def actualFirstDecoratedRawPatch432:
    ActualFirstSharedProtectedSiteTable432 N M L J (I:=I):=
  {T with order:=ord, z:=frm}
local notation "Td"=>actualFirstDecoratedRawPatch432 N M L J T ord frm
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box"=>Fin 4→Fin L
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)

/-- The literal raw predictor geometry uses neither order nor z;
it DOES retain the original independent actual tag decoder. -/
theorem actualFirstRawGeometryDecorationIrrelevant432:
    actualFirstRawMIDTaggedGeometry432 N M L J Td hL hNM axialDecode member decode δF δQ Cn=
    actualFirstRawMIDTaggedGeometry432 N M L J T hL hNM axialDecode member decode δF δQ Cn:=rfl

theorem actualFirstRawNoiseDecorationIrrelevant432
    (U:Paper.GaugeField(N*2))(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1):
    actualFirstRawTaggedNoise432 N M L J cutN Td hL hNM axialDecode member decode δF δQ Cn U a b hδ=
    actualFirstRawTaggedNoise432 N M L J cutN T hL hNM axialDecode member decode δF δQ Cn U a b hδ:=rfl

theorem actualFirstRawLikelihoodDecorationIrrelevant432
    (U:Paper.GaugeField(N*2))(a:Site M.val→TagA)(b:Link M.val→TagB):
    actualFirstRawTaggedLikelihood432 N M L J cutN Td hL hNM axialDecode member decode δF δQ Cn U a b=
    actualFirstRawTaggedLikelihood432 N M L J cutN T hL hNM axialDecode member decode δF δQ Cn U a b:=rfl

theorem actualFirstRawInputDecorationIrrelevant432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Paper.GaugeField(N*2))(W:Paper.GaugeField M)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(R:ℕ):
    actualFirstRawTaggedAllChannelInput432 N M L J cutN cutF cutOut Td hL hNM
      axialDecode member decode δF δQ Cn hard soft step v U Ubar W a b hδ R=
    actualFirstRawTaggedAllChannelInput432 N M L J cutN cutF cutOut T hL hNM
      axialDecode member decode δF δQ Cn hard soft step v U Ubar W a b hδ R:=rfl

/-- Keep the actual held physical A, z and Ubar. Only raw predictor
table decorations are irrelevant; do not re-create A using zero frames. -/
theorem actualFirstHeldRawDecorationIrrelevant432
    {Col Row:Type}[Fintype Col][DecidableEq Col][Fintype Row]
    (A:ActualFirstHeldPhysicalCoordinates N Col Row)
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(W:Config M.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:δQ≤1)(R:ℕ)(z:A.used→ℝ):
    actualFirstHeldRawTaggedInput432 A L J cutN cutOut Td hL hNM axialDecode member decode
      δF δQ Cn hard soft step v W a b hδ R z=
    actualFirstHeldRawTaggedInput432 A L J cutN cutOut T hL hNM axialDecode member decode
      δF δQ Cn hard soft step v W a b hδ R z:=rfl


/-- This is the literal input equality needed by the physical
owner callback: keep the actual A and its actual rawNative z.
The canonical numerical input uses A.cut and A.Ubar, not a
new raw sample, fixed zero frame, or new copied field. -/
theorem actualFirstHeldRawCanonicalMasterInput432
    {Col Row:Type}[Fintype Col][DecidableEq Col][Fintype Row]
    (A:ActualFirstHeldPhysicalCoordinates N Col Row)
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(W:Config M.val)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:δQ≤1)(R:ℕ)(z:A.used→ℝ):
    actualFirstHeldRawTaggedInput432 A L J cutN cutOut Td hL hNM
      axialDecode member decode δF δQ Cn hard soft step v W a b hδ R z=
    actualFirstRawTaggedAllChannelInput432 N M L J cutN A.cut cutOut
      T hL hNM axialDecode member decode δF δQ Cn hard soft step v
      (actualNativeFieldToPaper (N*2) A.cut (A.rawNative z))
      (actualNativeFieldToPaper (N*2) A.cut A.Ubar)
      (actualNativeFieldToPaper M cutOut W) a b hδ R:=rfl

end

section OwnerAnchor
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "F"=>RegisteredFace(N*2).val
local notation "B"=>RegisteredBond M.val
local notation "X"=>Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=RegisteredFace M.val)(K:=RegisteredFirstComplement N M)
variable (X0 X1:X)(regular:Finset(Link(N*2).val))
/-- The original five physical Pr anchor families agree under
literal stored fine/bond shape, not equality of moving raw values. -/
theorem actualFirstPrAnchorsSameShape432
    (hFine:∀p:F,X0.fx p=X1.fx p∧X0.fμ p=X1.fμ p∧X0.fν p=X1.fν p)
    (hBond:∀b:B,X0.bond b=X1.bond b):
    actualFirstOriginalPrAnchors432 N M L X0 cutF cutN regular=
      actualFirstOriginalPrAnchors432 N M L X1 cutF cutN regular:=by
  funext l
  rcases l with p|l
  · obtain ⟨h0,h1,h2⟩:=hFine p
    simp [actualFirstOriginalPrAnchors432,h0,h1,h2]
  · rcases l with b|l
    · simp [actualFirstOriginalPrAnchors432,physicalNoiseIncident,hBond b]
    · rcases l with x|l
      · rfl
      · rcases l <;> rfl
end OwnerAnchor
end Step17Source.Occupied.HardTwo

namespace XuGap.ActualFirstOwnerSiteTransport432
open ActualInnerOwnerRefinement851 ActualSeedOwnerCardinality851
noncomputable section
variable {Y Seed:Type}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]
variable {s0 s1:Seed→Finset Y}(h:s0=s1)(r:ℝ)

def moveInner (A:ActualInnerComponent s0 r):ActualInnerComponent s1 r:=
  cast (congrArg (fun s=>ActualInnerComponent s r) h) A
def moveFull (o:originalFullSeedComponent851 s0 r):originalFullSeedComponent851 s1 r:=
  cast (congrArg (fun s=>originalFullSeedComponent851 s r) h) o

theorem moveOwnerMembership (A:ActualInnerComponent s0 r)(o:originalFullSeedComponent851 s0 r)
    (hA:A∈actualInnerOwnersOfFull s0 r o):
    moveInner h r A∈actualInnerOwnersOfFull s1 r (moveFull h r o):=by
  subst s1
  simpa [moveInner,moveFull] using hA

theorem moveMask (A:ActualInnerComponent s0 r):
    actualInnerMask s1 r (moveInner h r A)=actualInnerMask s0 r A:=by
  subst s1
  rfl

theorem moveSeedCount (A:ActualInnerComponent s0 r):
    actualInnerSeeds s1 r (moveInner h r A)=actualInnerSeeds s0 r A:=by
  subst s1
  rfl

end
end XuGap.ActualFirstOwnerSiteTransport432
