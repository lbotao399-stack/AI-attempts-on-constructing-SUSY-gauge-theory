import Step05ActualNativeP2RowCellEquiv432
import Step05ActualNativeLiftWindowEmbedding432

/-! Actual P2 Gram row finite common window on the true signed cell
anchor, with all old F/E and noise rows carried exactly. This is the
row-side finite window needed for CᵀC comparison, not a truncated
selected affine A.L matrix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
variable {N M:ℕ+}
local instance p2WinN:NeZero N.val:=⟨N.ne_zero⟩
local instance p2WinM:NeZero M.val:=⟨M.ne_zero⟩
local instance p2WinMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
abbrev RawTopNativeP2RowPhysicalWindow432(L P:ℕ):Type:=RawTopNativeLiftWindow432 P×RawTopNativeP2RowCellLabel432 L

def rawTopNativeP2RowPhysicalWindowEmbed432(cut center:RawTopOrdinaryCoordinate432 N)(P:ℕ)(hP:2*P<M.val):
    RawTopNativeP2RowPhysicalWindow432 step.L P↪RawTopNativeJointRow432 N M where
  toFun p:=(rawTopNativeP2RowCellEquiv432 (hNM:=hNM) cut center).symm (rawTopNativeLiftWindowEmbed432 P hP p.1,p.2)
  inj' p q h:=by
    have hh:(rawTopNativeLiftWindowEmbed432 P hP p.1,p.2)=(rawTopNativeLiftWindowEmbed432 P hP q.1,q.2):=
      (rawTopNativeP2RowCellEquiv432 (hNM:=hNM) cut center).symm.injective h
    have h₁:rawTopNativeLiftWindowEmbed432 P hP p.1=rawTopNativeLiftWindowEmbed432 P hP q.1:=
      congrArg (fun u:NativeSite M.val×RawTopNativeP2RowCellLabel432 step.L=>u.1) hh
    have h₂:p.2=q.2:=congrArg (fun u:NativeSite M.val×RawTopNativeP2RowCellLabel432 step.L=>u.2) hh
    exact Prod.ext ((rawTopNativeLiftWindowEmbed432 P hP).injective h₁) h₂

theorem rawTopNativeP2RowPhysicalWindowAnchor432(cut center:RawTopOrdinaryCoordinate432 N)(P:ℕ)(hP:2*P<M.val)
    (p:RawTopNativeP2RowPhysicalWindow432 step.L P):
    rawTopNativeP2RowAnchor432 N M step.L cut center (rawTopNativeP2RowPhysicalWindowEmbed432 (hNM:=hNM) cut center P hP p)=
      rawTopNativeLiftWindowEmbed432 P hP p.1:=by
  rw [rawTopNativeP2RowCellAnchor432 (hNM:=hNM)]
  change ((rawTopNativeP2RowCellEquiv432 (hNM:=hNM) cut center) ((rawTopNativeP2RowCellEquiv432 (hNM:=hNM) cut center).symm _)).1=_
  rw [Equiv.apply_symm_apply]

theorem rawTopNativeP2RowPhysicalWindowOutsideFar432(cut center:RawTopOrdinaryCoordinate432 N)(P:ℕ)(hP:2*P<M.val)
    (p:RawTopNativeJointRow432 N M)
    (hp:∀q:RawTopNativeP2RowPhysicalWindow432 step.L P,
      rawTopNativeP2RowPhysicalWindowEmbed432 (hNM:=hNM) cut center P hP q≠p):
    (P:ℝ)<dist (0:NativeSite M.val) (rawTopNativeP2RowAnchor432 N M step.L cut center p):=by
  by_contra! h
  obtain ⟨z,hz⟩:=rawTopNativeLiftWindowCoversBall432 P hP _ h
  let u:=rawTopNativeP2RowCellEquiv432 (hNM:=hNM) cut center p
  have hA:rawTopNativeP2RowAnchor432 N M step.L cut center p=u.1:=rawTopNativeP2RowCellAnchor432 (hNM:=hNM) cut center p
  have he:rawTopNativeP2RowPhysicalWindowEmbed432 (hNM:=hNM) cut center P hP (z,u.2)=p:=by
    change (rawTopNativeP2RowCellEquiv432 (hNM:=hNM) cut center).symm (rawTopNativeLiftWindowEmbed432 P hP z,u.2)=p
    rw [hz,hA,Prod.eta]
    exact (rawTopNativeP2RowCellEquiv432 (hNM:=hNM) cut center).symm_apply_apply p
  exact hp _ he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2RowPhysicalWindowAnchor432
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2RowPhysicalWindowOutsideFar432
