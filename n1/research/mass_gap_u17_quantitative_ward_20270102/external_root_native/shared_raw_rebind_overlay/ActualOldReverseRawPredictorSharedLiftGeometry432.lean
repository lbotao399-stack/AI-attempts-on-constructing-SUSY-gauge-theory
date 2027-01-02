import ActualOldReverseRawTaggedPredictor432
import B7ActualOldOrdinarySharedReferenceTable432
import ActualOrderedStationaryFrameTable432
import ActualOldNativeRawSharedSiteGeometry432

/-! Actual raw tagged predictor geometry from the SAME original
identity-channel copied reference site's literal lifted patch
geometry, not its numerical minimizing frame values. Original
all-order pair/root paths, actual patch positive edges and faces
from true lifted membership, actual axial root/order tag decoder
and centered J-fold sample label member. No raw field replaced
by copied field. Fixed physical patch uniqueness/completeness,
actual alternative decoder and eligibility source remain.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualOldReverseRawTaggedPredictor432
  ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeCanonicalLiftPath851 ActualRepairCompatiblePair851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/- The actual native geometry module now owns the identical
patch unit/edge/face definitions and Fintype instances. -/

variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "P" => T.sites actualFirstIdentityChannel432
local notation "Lift" => (P).lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩

/-- The raw predictor uses exactly the identity-channel original
physical site table's geometric site, root and all pair paths.
Only its numerical z field is NOT reused. Actual root/order
fallback alternatives come from the original finite tag labels. -/
def actualOldRawSharedLiftPredictorGeometry432
    {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
    (axialDecode:Site M.val→TagA→I×FrameOrder)
    (member:Link M.val→TagB→I)
    (decode:Link M.val→(Fin step.J→Box)→TagB)
    (δF δQ Cn:ℝ):
    RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=I)(Order:=FrameOrder)
      (TagA:=TagA)(TagB:=TagB)(Box:=Box)
      (Edge:=ActualOldRawPatchEdge432 Lift)(Face:=ActualOldRawPatchFace432 Lift) step.J:=
  actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T.sites actualFirstIdentityChannel432)
    axialDecode member decode δF δQ Cn

/-- The current older wrapper is definitionally the one native
shared-site geometry. Existing downstream proofs can rewrite this
without changing a physical predictor/tag draw. -/
theorem actualOldRawSharedLiftPredictorNativeEqJan02
    {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
    (axialDecode:Site M.val→TagA→I×FrameOrder)
    (member:Link M.val→TagB→I)
    (decode:Link M.val→(Fin step.J→Box)→TagB)
    (δF δQ Cn:ℝ):
    actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn=
      actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM)
        (T.sites actualFirstIdentityChannel432) axialDecode member decode δF δQ Cn:=rfl

/-- Exact centered uniform draw alternative, when the original
reference tag alphabet retains the full J-fold draw tuple.
If the original tag is an offset label, instead use the above
constructor with its actual pushforward decoder and member
receipt. Never switch alphabets inside a fixed selected law. -/
def actualOldRawSharedLiftTuplePredictorGeometry432
    {TagA:Type*}[Fintype TagA][Nonempty TagA]
    (axialDecode:Site M.val→TagA→I×FrameOrder)(δF δQ Cn:ℝ):
    RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=I)(Order:=FrameOrder)
      (TagA:=TagA)(TagB:=ActualFirstVariableOffsetChoice step.L step.J)(Box:=Box)
      (Edge:=ActualOldRawPatchEdge432 Lift)(Face:=ActualOldRawPatchFace432 Lift) step.J:=
  actualOldRawSharedLiftPredictorGeometry432 T axialDecode (fun _ d=>(P).member d)
    (fun _ d=>d) δF δQ Cn

theorem actualOldRawSharedLiftTupleMember432
    {TagA:Type*}[Fintype TagA][Nonempty TagA]
    (axialDecode:Site M.val→TagA→I×FrameOrder)(δF δQ Cn:ℝ)
    (e:Link M.val)(d:ActualFirstVariableOffsetChoice step.L step.J):
    let G:=actualOldRawSharedLiftTuplePredictorGeometry432 T axialDecode δF δQ Cn
    Lift (G.sampleLeft e d)=actualFirstVariableOffset step.L step.J d ∧
      Lift (G.sampleRight e d)=actualFirstVariableOffset step.L step.J d:=by
  intro G
  exact ⟨(P).memberLift d,(P).memberLift d⟩
/-- All actual raw preliminary/root and pair guard routes are
exactly the original protected complete all-order guard.
No chosen numerical T.z or T.order removes a candidate. -/
theorem actualOldRawSharedLiftGuard432
    {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
    (axialDecode:Site M.val→TagA→I×FrameOrder)(member:Link M.val→TagB→I)
    (decode:Link M.val→(Fin step.J→Box)→TagB)(δF δQ Cn:ℝ)
    (U:Config N.val)(y:Site M.val):
    let G:=actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
    rawSiteOK432 G U y↔actualAllOrderFrameGuard U (fineCenter step.L step.hL hNM y) Lift δF:=by
  intro G
  have hroot:endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (Lift (P).r0))=
      fineCenter step.L step.hL hNM y:=by simp [(P).rootLift,canonicalRoute,axisRoute,endSigned]
  constructor
  · intro h σ π i j
    have hh:=h i j π σ
    simpa [rawSiteOK432,rawRoot432,rawPair432,G,actualOldRawSharedLiftPredictorGeometry432,actualOldNativeRawSharedSiteGeometry432,hroot] using hh
  · intro h i j π σ
    have hh:=h σ π i j
    simpa [rawSiteOK432,rawRoot432,rawPair432,G,actualOldRawSharedLiftPredictorGeometry432,actualOldNativeRawSharedSiteGeometry432,hroot] using hh

/-- Actual length-L connector, same relative lifted member at both
root patches. Native signed net equality and actual fineCenter
spacing imply true endpoint, with periodic evaluation only after
lifted path construction. -/
theorem actualOldRawSharedLiftConnectorEndpoint432
    (e:Link M.val)(i:I):
    endSigned (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute (Lift i)))
      (List.replicate step.L (.inl e.2))=
    endSigned (fineCenter step.L step.hL hNM (advance e.1 e.2)) (canonicalRoute (Lift i)):=by
  have hc:=fineCenterStraightEnd step.L step.hL hNM e.1 e.2
  change endSigned (fineCenter step.L step.hL hNM e.1) (List.replicate step.L (.inl e.2))=
    fineCenter step.L step.hL hNM (advance e.1 e.2) at hc
  rw [←hc,←endSigned_append,←endSigned_append]
  apply actualSameLiftEnd
  intro j
  simp [signedNet_append,add_comm]
end
end Step17Source.Occupied.Marked
