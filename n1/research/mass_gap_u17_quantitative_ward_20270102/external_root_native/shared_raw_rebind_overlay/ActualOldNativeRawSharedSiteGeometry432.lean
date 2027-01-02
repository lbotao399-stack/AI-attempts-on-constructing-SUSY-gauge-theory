import ActualOldNativeRawTaggedPredictorCore432
import B7ActualOldOrdinarySharedReferenceTable432
/-! Staging import rebind: use the existing full ordinary old
site-table/step source rather than its duplicate extracted
native core; all original declaration bodies below unchanged.
Same actual original raw shared lifted patch geometry, from literal
shared site table P rather than its enclosing B7 copied-data structure.
Exact P.lift/r0 and actual tag decoder/member, no numerical z reused. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldRawPatchUnit432 (μ:Fin 4):LiftVector:=
  fun ν=>if ν=μ then 1 else 0

/-- Positive stored edge of the literal lifted patch, with actual
two endpoint members. Membership is by integer displacement,
not shortest periodic distance or numerical weak-field test. -/
abbrev ActualOldRawPatchEdge432 (lift:I→LiftVector):Type:=
  {e:I×I×Fin 4//lift e.2.1=lift e.1+actualOldRawPatchUnit432 e.2.2}

/-- Actual positive sorted plaquettes of the complete lifted patch,
all four vertices present. Distinct true lifted site labels are
required by the original patch fit. -/
abbrev ActualOldRawPatchFace432 (lift:I→LiftVector):Type:=
  {p:I×Fin 4×Fin 4//p.2.1<p.2.2 ∧
    (∃j,lift j=lift p.1+actualOldRawPatchUnit432 p.2.1) ∧
    (∃j,lift j=lift p.1+actualOldRawPatchUnit432 p.2.2) ∧
    (∃j,lift j=lift p.1+actualOldRawPatchUnit432 p.2.1+actualOldRawPatchUnit432 p.2.2)}

noncomputable instance actualOldRawPatchEdgeFintype432 (lift:I→LiftVector):
    Fintype (ActualOldRawPatchEdge432 lift):=Fintype.ofFinite _
noncomputable instance actualOldRawPatchFaceFintype432 (lift:I→LiftVector):
    Fintype (ActualOldRawPatchFace432 lift):=Fintype.ofFinite _


variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (P:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
local notation "Lift" => P.lift
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
def actualOldNativeRawSharedSiteGeometry432
    {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
    (axialDecode:Site M.val→TagA→I×FrameOrder)
    (member:Link M.val→TagB→I)
    (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
    (δF δQ Cn:ℝ):
    RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=I) (Order:=FrameOrder)
      (TagA:=TagA) (TagB:=TagB) (Box:=Fin 4→Fin step.L)
      (Edge:=ActualOldRawPatchEdge432 Lift) (Face:=ActualOldRawPatchFace432 Lift) step.J where
  L:=step.L
  site y i:=endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (Lift i))
  root _:=(P).r0
  pairPath _ i j o:=actualOrderedLiftRoute o (Lift j-Lift i)
  rootPath _ i o:=actualOrderedLiftRoute o (Lift i)
  axialRoot y a:=endSigned (fineCenter step.L step.hL hNM y)
    (canonicalRoute (Lift (axialDecode y a).1))
  axialPath y a i:=actualOrderedLiftRoute (axialDecode y a).2 (Lift i-Lift (axialDecode y a).1)
  edgeStart _ e:=e.val.1
  edgeEnd _ e:=e.val.2.1
  edgeAxis _ e:=e.val.2.2
  face y p:=(endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (Lift p.val.1)),
    p.val.2.1,p.val.2.2)
  sampleLeft e b:=member e b
  sampleRight e b:=member e b
  decode:=decode
  δF:=δF
  δQ:=δQ
  Cn:=Cn


end
end Step17Source.Occupied.Marked

