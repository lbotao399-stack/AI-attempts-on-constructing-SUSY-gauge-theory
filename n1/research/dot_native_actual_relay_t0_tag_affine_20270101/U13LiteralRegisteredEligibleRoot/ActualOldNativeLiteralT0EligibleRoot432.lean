import ActualOldNativeRawSharedRectEligibleRoot432
import ActualOldNativeT0RectEquivalence432
import ActualOldNativeLiteralT0RawGeometry432
import ActualOldNativeExistingT0RawDecode432
/-! Genuine original eligible axial tag on literal T0 and on an actual
registered complete existing T0 table. Decoder is the literal product
of true site label and axis order (or its existing-label transport).
The exact sufficient physical threshold is Cn ≥ 4·(2P+1). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameCompletedProjector851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I₀" => ActualOldNativeT0Label432 step.L step.J
local notation "A₀" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B₀" => ActualOldNativeT0BondTag432 step.L step.J
local notation "p" => actualOldNativeT0Side432 step.L step.J
local instance : Nonempty B₀:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (δF δQ Cn:ℝ)

/-- Conditional arithmetic reentry for the released modern source
(Patch.lean eligible, Pick.lean viable at 3456e5e): axial factor
at least 16 multiplying side 2R+1. Equality to an older installed
Cn remains the explicit hRegistered assumption. -/
theorem actualOldNativeT0RegisteredAxialFactorLower432(axialFactor:ℝ)(hAx:16≤axialFactor)
    (hRegistered:Cn=axialFactor*(p:ℝ)):4*(p:ℝ)≤Cn:=by
  rw [hRegistered]
  exact mul_le_mul_of_nonneg_right (by linarith : (4:ℝ)≤axialFactor) (by positivity)

theorem actualOldNativeLiteralT0EligibleRootForOrder432(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec I₀)(U:Config N.val)(y:Site M.val)(hCn:4*(p:ℝ)≤Cn)(o:FrameOrder):
    ∃a:A₀,rawSiteEligible432
      (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) U y a ∧ a.2=o:=by
  let T:=actualOldNativeLiteralT0432 step.L step.J hNM order zz
  have hp:0<p:=by unfold actualOldNativeT0Side432;omega
  exact actualOldNativeRawSharedEligibleRootForOrder432 (hNM:=hNM) T
    (fun (_:Site M.val) (a:A₀)=>a) (fun (_:Link M.val) (b:B₀)=>b.val)
    (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn p
    (actualOldNativeT0LiteralRectEquiv432 step.L step.J)
    (fun i=>actualOldNativeT0RectLift432 step.L step.J i) U y hp hCn (fun a=>⟨a,rfl⟩) o

theorem actualOldNativeLiteralT0EligibleRoot432(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec I₀)(U:Config N.val)(y:Site M.val)(hCn:4*(p:ℝ)≤Cn):
    ∃a:A₀,rawSiteEligible432
      (actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order zz δF δQ Cn) U y a:=by
  obtain ⟨a,ha,ho⟩:=actualOldNativeLiteralT0EligibleRootForOrder432 (hNM:=hNM) δF δQ Cn order zz U y hCn (Equiv.refl _)
  exact ⟨a,ha⟩

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (hInj:Function.Injective T.lift)
variable (hBound:∀u k,|T.lift u k|≤((actualOldNativeT0Radius432 step.L step.J):ℤ))
variable (hCover:∀z:LiftVector,(∀k,|z k|≤((actualOldNativeT0Radius432 step.L step.J):ℤ))→∃u,T.lift u=z)
local notation "E" => actualOldNativeT0ExistingLabelEquiv432 step.L step.J T hInj hBound hCover
include hInj hBound hCover
theorem actualOldNativeExistingT0EligibleRootForOrder432(U:Config N.val)(y:Site M.val)(hCn:4*(p:ℝ)≤Cn)(o:FrameOrder):
    ∃a:A₀,rawSiteEligible432
      (actualOldNativeExistingT0RawGeometry432 (hNM:=hNM) T hInj hBound hCover δF δQ Cn) U y a ∧ a.2=o:=by
  have hp:0<p:=by unfold actualOldNativeT0Side432;omega
  have hSurj:Function.Surjective (fun a:A₀=>((E).symm a.1,a.2)):=by
    intro q
    refine ⟨((E) q.1,q.2),?_⟩
    simp
  exact actualOldNativeRawSharedEligibleRootForOrder432 (hNM:=hNM) T
    (fun (_:Site M.val) (a:A₀)=>((E).symm a.1,a.2)) (fun (_:Link M.val) (b:B₀)=>(E).symm b.val)
    (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn p
    (actualOldNativeT0ExistingRectEquiv432 step.L step.J T hInj hBound hCover)
    (actualOldNativeT0ExistingRectLift432 step.L step.J T hInj hBound hCover) U y hp hCn hSurj o

theorem actualOldNativeExistingT0EligibleRoot432(U:Config N.val)(y:Site M.val)(hCn:4*(p:ℝ)≤Cn):
    ∃a:A₀,rawSiteEligible432
      (actualOldNativeExistingT0RawGeometry432 (hNM:=hNM) T hInj hBound hCover δF δQ Cn) U y a:=by
  obtain ⟨a,ha,ho⟩:=actualOldNativeExistingT0EligibleRootForOrder432 (hNM:=hNM) δF δQ Cn T hInj hBound hCover U y hCn (Equiv.refl _)
  exact ⟨a,ha⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeT0RegisteredAxialFactorLower432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0EligibleRootForOrder432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0EligibleRoot432
#print axioms Step17Source.Occupied.Marked.actualOldNativeExistingT0EligibleRootForOrder432
#print axioms Step17Source.Occupied.Marked.actualOldNativeExistingT0EligibleRoot432
