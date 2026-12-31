import ActualOldReverseRawPredictorSharedLiftGeometry432
import ActualLemma11ReferenceComponentArrays432
import Step05ActualFirstSharedProtectedSitePsi432

/-! Actual FIRST raw predictor and H1 value from SAME physical
hard2→MID field (fermionLinks of moving raw fine U), original
shared first lifted patch and same held tags. Reuse generic raw
tagged Borel predictor, not old copied numerical minimizing frame
or repaired MID. No extra hard noise. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)(L J:ℕ)(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩

/-- Same literal original first soft predictor patch at MID.
The geometry does not use copied-field numerical T.z or chosen
T.order to delete any original candidate. -/
def actualFirstRawMIDTaggedGeometry432
    {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
    (axialDecode:Site M.val→TagA→I×FrameOrder)
    (member:Link M.val→TagB→I)
    (decode:Link M.val→(Fin J→Box)→TagB)
    (δF δQ Cn:ℝ):
    RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=I)(Order:=FrameOrder)
      (TagA:=TagA)(TagB:=TagB)(Box:=Box)
      (Edge:=ActualOldRawPatchEdge432 T.lift)(Face:=ActualOldRawPatchFace432 T.lift) J where
  L:=L
  site y i:=endSigned (fineCenter L hL hNM y) (canonicalRoute (T.lift i))
  root _:=T.r0
  pairPath _ i j o:=actualOrderedLiftRoute o (T.lift j-T.lift i)
  rootPath _ i o:=actualOrderedLiftRoute o (T.lift i)
  axialRoot y a:=endSigned (fineCenter L hL hNM y)
    (canonicalRoute (T.lift (axialDecode y a).1))
  axialPath y a i:=actualOrderedLiftRoute (axialDecode y a).2
    (T.lift i-T.lift (axialDecode y a).1)
  edgeStart _ e:=e.val.1
  edgeEnd _ e:=e.val.2.1
  edgeAxis _ e:=e.val.2.2
  face y p:=(endSigned (fineCenter L hL hNM y) (canonicalRoute (T.lift p.val.1)),
    p.val.2.1,p.val.2.2)
  sampleLeft e b:=member e b
  sampleRight e b:=member e b
  decode:=decode
  δF:=δF
  δQ:=δQ
  Cn:=Cn

/-- Precisely if actual original tag alphabet is ordered J-fold
draw tuple. Otherwise call preceding geometry with literal
original offset pushforward decoder; do not replace that law. -/
def actualFirstRawMIDTaggedTupleGeometry432
    {TagA:Type*}[Fintype TagA][Nonempty TagA]
    (axialDecode:Site M.val→TagA→I×FrameOrder)(δF δQ Cn:ℝ):
    RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=I)(Order:=FrameOrder)
      (TagA:=TagA)(TagB:=ActualFirstVariableOffsetChoice L J)(Box:=Box)
      (Edge:=ActualOldRawPatchEdge432 T.lift)(Face:=ActualOldRawPatchFace432 T.lift) J:=
  actualFirstRawMIDTaggedGeometry432 N M L J T hL hNM axialDecode
    (fun _ d=>T.member d) (fun _ d=>d) δF δQ Cn

def actualFirstRawMIDConfig432 (U:Paper.GaugeField(N*2)):Config N.val:=
  sourceConfig N cutN (Paper.fermionLinks U)

variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualFirstRawMIDTaggedGeometry432 N M L J T hL hNM
  axialDecode member decode δF δQ Cn

def actualFirstRawTaggedNoise432 (U:Paper.GaugeField(N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1):Config M.val:=
  rawPredictor432 G (actualFirstRawMIDConfig432 N cutN U) a b hδ

/-- The actual H1 tree has unit value, frame and connector use
the exact SAME numerical branch/eligibility/mean as raw noise.
Original physical tag alphabet and shared labels unchanged. -/
def actualFirstRawTaggedLikelihood432 (U:Paper.GaugeField(N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB):ActualReferenceTag M→ℝ
  | .tree _=>1
  | .frame y=>rawReverseLikelihood432 G (actualFirstRawMIDConfig432 N cutN U) a b (y,none)
  | .connector y i=>rawReverseLikelihood432 G (actualFirstRawMIDConfig432 N cutN U) a b (y,some i)

theorem actualFirstRawTaggedNoiseAt432 (U:Paper.GaugeField(N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(e:Link M.val):
    actualFirstRawTaggedNoise432 N M L J cutN T hL hNM axialDecode member decode δF δQ Cn U a b hδ e=
      rawSelectedBond432 G (actualFirstRawMIDConfig432 N cutN U) a b hδ e:=rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawTaggedNoiseAt432
