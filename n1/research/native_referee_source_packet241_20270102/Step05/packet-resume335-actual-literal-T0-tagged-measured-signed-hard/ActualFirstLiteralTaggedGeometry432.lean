import ActualFirstLiteralT0TagsCore432
import ActualOldNativeRawSharedSiteGeometry432
import Step05ActualNativeAffineRectMean432

/-! Literal original §7.1 axial and bond roster for the same shared
complete centered site table. The decoder is the exact image of the
ordered original J-fold draws, not an independent fitted map. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
variable {N M:ℕ+}{step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "IP" => ActualOldNativeT0Label432 step.L step.J
local notation "TA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "TB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty (Fin step.J→Fin 4→Fin step.L):=⟨fun _ _=>⟨0,step.hL⟩⟩
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
variable (order:Site M.val→FrameOrder)(z:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
include hNM order z

def actualFirstLiteralTaggedGeometry432 (δF δQ Cn:ℝ):
    RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=ActualOldNativeT0Label432 step.L step.J) (Order:=FrameOrder)
      (TagA:=ActualOldNativeT0AxialTag432 step.L step.J) (TagB:=ActualOldNativeT0BondTag432 step.L step.J)
      (Box:=Fin 4→Fin step.L)
      (Edge:=ActualOldRawPatchEdge432 (actualOldNativeT0Lift432 step.L step.J))
      (Face:=ActualOldRawPatchFace432 (actualOldNativeT0Lift432 step.L step.J)) step.J:=
  actualOldNativeRawSharedSiteGeometry432 (step:=step) (hNM:=hNM) (actualOldNativeLiteralT0432 (N:=N) (M:=M) step.L step.J hNM order z)
    (TagA:=ActualOldNativeT0AxialTag432 step.L step.J) (TagB:=ActualOldNativeT0BondTag432 step.L step.J)
    (fun _ (a:ActualOldNativeT0AxialTag432 step.L step.J)=>a)
    (fun _ (t:ActualOldNativeT0BondTag432 step.L step.J)=>t.val)
    (fun _ d=>actualOldNativeT0BondDecode432 step.L step.J d) δF δQ Cn

theorem actualFirstLiteralTaggedMember432
    (d:ActualFirstVariableOffsetChoice step.L step.J):
    (actualOldNativeT0BondDecode432 step.L step.J d).val=(actualOldNativeLiteralT0432 (N:=N) (M:=M) step.L step.J hNM order z).member d:=rfl

theorem actualFirstLiteralTaggedPatch432:
    (∀q j,|(actualOldNativeLiteralT0432 (N:=N) (M:=M) step.L step.J hNM order z).lift q j|≤((actualOldNativeT0Radius432 step.L step.J:ℕ):ℤ))∧
      ∀j,∑q:ActualOldNativeT0Label432 step.L step.J,((actualOldNativeLiteralT0432 (N:=N) (M:=M) step.L step.J hNM order z).lift q j:ℝ)=0:=by
  constructor
  · exact actualOldNativeT0LiftBounds432 step.L step.J
  · intro j
    change ∑q:ActualOldNativeT0Label432 step.L step.J,((actualOldNativeT0Lift432 step.L step.J q j:ℤ):ℝ)=0
    have h:=actualAffinePatchOffsetMean432 (actualOldNativeT0Radius432 step.L step.J) j
    unfold actualOldNativeT0Lift432
    exact_mod_cast h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstLiteralTaggedMember432
#print axioms Step17Source.Occupied.Marked.actualFirstLiteralTaggedPatch432
#print axioms Step17Source.Occupied.Marked.actualFirstLiteralTaggedGeometry432
#check @Step17Source.Occupied.Marked.actualFirstLiteralTaggedGeometry432
set_option pp.all true in
#print Step17Source.Occupied.Marked.actualFirstLiteralTaggedMember432
