import Step05ActualNativeLiftWindowEmbedding432
import Step05ActualNativeJointAnchor432

/-! Genuine full original joint tangent window in each physical period:
all actual fine residue/direction/color slots and frame slot per cell.
The common finite lifted roster is transported by the true native cell
equivalence, so outside means an actual anchor beyond the window. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
variable {N M:ℕ+}
local instance jointPhysicalWinN:NeZero N.val:=⟨N.ne_zero⟩
local instance jointPhysicalWinM:NeZero M.val:=⟨M.ne_zero⟩
local instance jointPhysicalWinMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}

abbrev RawTopNativeJointPhysicalWindow432(L P:ℕ):Type:=RawTopNativeLiftWindow432 P×RawTopBlochSlot432 L×Fin 3

def rawTopNativeJointPhysicalWindowEmbed432(P:ℕ)(hP:2*P<M.val):
    RawTopNativeJointPhysicalWindow432 step.L P↪RawTopOriginalJointTangent432 N M where
  toFun p:=(rawTopNativeJointCellEquiv432 (hNM:=hNM)).symm (rawTopNativeLiftWindowEmbed432 P hP p.1,p.2)
  inj' p q h:=by
    have hh: (rawTopNativeLiftWindowEmbed432 P hP p.1,p.2)=
        (rawTopNativeLiftWindowEmbed432 P hP q.1,q.2):=
      (rawTopNativeJointCellEquiv432 (hNM:=hNM)).symm.injective h
    have h₁:rawTopNativeLiftWindowEmbed432 P hP p.1=rawTopNativeLiftWindowEmbed432 P hP q.1:=
      congrArg (fun u:NativeSite M.val×RawTopBlochSlot432 step.L×Fin 3=>u.1) hh
    have h₂:p.2=q.2:=congrArg (fun u:NativeSite M.val×RawTopBlochSlot432 step.L×Fin 3=>u.2) hh
    exact Prod.ext ((rawTopNativeLiftWindowEmbed432 P hP).injective h₁) h₂

theorem rawTopNativeJointPhysicalWindowAnchor432(P:ℕ)(hP:2*P<M.val)(p:RawTopNativeJointPhysicalWindow432 step.L P):
    rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L (rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM) P hP p)=
      rawTopNativeLiftWindowEmbed432 P hP p.1:=by
  rw [rawTopNativeJointCellAnchor432 (hNM:=hNM)]
  change ((rawTopNativeJointCellEquiv432 (hNM:=hNM)) ((rawTopNativeJointCellEquiv432 (hNM:=hNM)).symm _)).1=_
  rw [Equiv.apply_symm_apply]

theorem rawTopNativeJointPhysicalWindowOutsideFar432(P:ℕ)(hP:2*P<M.val)(p:RawTopOriginalJointTangent432 N M)
    (hp:∀q:RawTopNativeJointPhysicalWindow432 step.L P,rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM) P hP q≠p):
    (P:ℝ)<dist (0:NativeSite M.val) (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L p):=by
  by_contra! h
  obtain ⟨z,hz⟩:=rawTopNativeLiftWindowCoversBall432 P hP _ h
  let u:RawTopCoarseFourierSite432 M.val×RawTopBlochSlot432 step.L×Fin 3:=rawTopNativeJointCellEquiv432 (hNM:=hNM) p
  have hA:rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L p=u.1:=rawTopNativeJointCellAnchor432 (hNM:=hNM) p
  have he:rawTopNativeJointPhysicalWindowEmbed432 (hNM:=hNM) P hP (z,u.2)=p:=by
    change (rawTopNativeJointCellEquiv432 (hNM:=hNM)).symm (rawTopNativeLiftWindowEmbed432 P hP z,u.2)=p
    rw [hz,hA,Prod.eta]
    exact (rawTopNativeJointCellEquiv432 (hNM:=hNM)).symm_apply_apply p
  exact hp _ he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointPhysicalWindowAnchor432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointPhysicalWindowOutsideFar432
