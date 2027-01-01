import ActualOldNativeLiteralT0PhysicalMean432
import ActualOldNativeLiteralT0Registration432
/-! Transport the literal T0 tags through an actual existing complete
centered table label equivalence. The registered decoder is not imposed
on an arbitrary unregistered historical tag bank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851
noncomputable section
set_option maxHeartbeats 1000000
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (hInj:Function.Injective T.lift)
variable (hBound:∀u k,|T.lift u k|≤((actualOldNativeT0Radius432 step.L step.J):ℤ))
variable (hCover:∀z:LiftVector,(∀k,|z k|≤((actualOldNativeT0Radius432 step.L step.J):ℤ))→∃u,T.lift u=z)
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B" => ActualOldNativeT0BondTag432 step.L step.J
local notation "E" => actualOldNativeT0ExistingLabelEquiv432 step.L step.J T hInj hBound hCover
local instance : Nonempty B:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
include hInj hBound hCover
def actualOldNativeExistingT0RawGeometry432 (δF δQ Cn:ℝ):
    RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=I) (Order:=FrameOrder)
      (TagA:=A) (TagB:=B) (Box:=Fin 4→Fin step.L)
      (Edge:=ActualOldRawPatchEdge432 T.lift) (Face:=ActualOldRawPatchFace432 T.lift) step.J:=
  actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T
    (fun (_:Site M.val) (a:A)=>((E).symm a.1,a.2))
    (fun (_:Link M.val) (b:B)=>(E).symm b.val)
    (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn

variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeExistingT0RawGeometry432 (hNM:=hNM) T hInj hBound hCover δF δQ Cn

theorem actualOldNativeExistingT0RawDecodeMember432(e:Link M.val)(d:ActualFirstVariableOffsetChoice step.L step.J):
    (G).sampleLeft e ((G).decode e d)=T.member d ∧
    (G).sampleRight e ((G).decode e d)=T.member d:=by
  have hmem:=actualOldNativeT0ExistingLabelMember432 step.L step.J T hInj hBound hCover d
  have he:(E).symm (actualOldNativeT0Member432 step.L step.J d)=T.member d:=by
    rw [←hmem]
    exact Equiv.symm_apply_apply E _
  exact ⟨he,he⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeExistingT0RawDecodeMember432
