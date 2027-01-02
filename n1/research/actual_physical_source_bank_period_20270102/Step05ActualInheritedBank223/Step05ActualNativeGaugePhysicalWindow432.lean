import Step05ActualNativeLiftWindowEmbedding432
import Step05ActualNativeGaugeCellShell432

/-! Actual original gauge-column common lifted window, retaining every
fine residue and physical color at each actual coarse anchor. Needed
for literal G0,T0,L0 products across periods. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualCenteredCellLabelCount851
variable {N M:ℕ+}
local instance gWinN:NeZero N.val:=⟨N.ne_zero⟩
local instance gWinM:NeZero M.val:=⟨M.ne_zero⟩
local instance gWinMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "L"=>step.L
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "cell"=>actualOldUncutPhysicalCellEquiv432 L step.hL hNM
abbrev RawTopNativeGaugePhysicalWindow432(l P:ℕ):Type:=RawTopNativeLiftWindow432 P×MidResidue l×Fin 3

def rawTopNativeGaugeCellEquiv432:RawTopOriginalGaugeSite432 N≃NativeSite M.val×MidResidue L×Fin 3 where
  toFun p:=(E ((cell) p.1).1,((cell) p.1).2,p.2)
  invFun p:=((cell).symm ((E).symm p.1,p.2.1),p.2.2)
  left_inv p:=by simp
  right_inv p:=by rcases p with ⟨y,r,c⟩;simp

theorem rawTopNativeGaugeCellAnchor432(p:RawTopOriginalGaugeSite432 N):
    rawTopNativeFineGaugeAnchor432 N M L p=(rawTopNativeGaugeCellEquiv432 (hNM:=hNM) p).1:=by
  change nativeCenteredParent (m:=M.val) L p.1=E ((E).symm (nativeCenteredParent (m:=M.val) L p.1))
  rw [Equiv.apply_symm_apply]

def rawTopNativeGaugePhysicalWindowEmbed432(P:ℕ)(hP:2*P<M.val):
    RawTopNativeGaugePhysicalWindow432 L P↪RawTopOriginalGaugeSite432 N where
  toFun p:=(rawTopNativeGaugeCellEquiv432 (hNM:=hNM)).symm (rawTopNativeLiftWindowEmbed432 P hP p.1,p.2)
  inj' p q h:=by
    have hh:(rawTopNativeLiftWindowEmbed432 P hP p.1,p.2)=(rawTopNativeLiftWindowEmbed432 P hP q.1,q.2):=
      (rawTopNativeGaugeCellEquiv432 (hNM:=hNM)).symm.injective h
    have h₁:rawTopNativeLiftWindowEmbed432 P hP p.1=rawTopNativeLiftWindowEmbed432 P hP q.1:=
      congrArg (fun u:NativeSite M.val×MidResidue L×Fin 3=>u.1) hh
    have h₂:p.2=q.2:=congrArg (fun u:NativeSite M.val×MidResidue L×Fin 3=>u.2) hh
    exact Prod.ext ((rawTopNativeLiftWindowEmbed432 P hP).injective h₁) h₂

theorem rawTopNativeGaugePhysicalWindowAnchor432(P:ℕ)(hP:2*P<M.val)(p:RawTopNativeGaugePhysicalWindow432 L P):
    rawTopNativeFineGaugeAnchor432 N M L (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hP p)=
      rawTopNativeLiftWindowEmbed432 P hP p.1:=by
  rw [rawTopNativeGaugeCellAnchor432 (hNM:=hNM)]
  change ((rawTopNativeGaugeCellEquiv432 (hNM:=hNM)) ((rawTopNativeGaugeCellEquiv432 (hNM:=hNM)).symm _)).1=_
  rw [Equiv.apply_symm_apply]

theorem rawTopNativeGaugePhysicalWindowOutsideFar432(P:ℕ)(hP:2*P<M.val)(p:RawTopOriginalGaugeSite432 N)
    (hp:∀q:RawTopNativeGaugePhysicalWindow432 L P,rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hP q≠p):
    (P:ℝ)<dist (0:NativeSite M.val) (rawTopNativeFineGaugeAnchor432 N M L p):=by
  by_contra! h
  obtain ⟨z,hz⟩:=rawTopNativeLiftWindowCoversBall432 P hP _ h
  let u:=rawTopNativeGaugeCellEquiv432 (hNM:=hNM) p
  have hA:rawTopNativeFineGaugeAnchor432 N M L p=u.1:=rawTopNativeGaugeCellAnchor432 (hNM:=hNM) p
  have he:rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hP (z,u.2)=p:=by
    change (rawTopNativeGaugeCellEquiv432 (hNM:=hNM)).symm (rawTopNativeLiftWindowEmbed432 P hP z,u.2)=p
    rw [hz,hA,Prod.eta]
    exact (rawTopNativeGaugeCellEquiv432 (hNM:=hNM)).symm_apply_apply p
  exact hp _ he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeCellAnchor432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugePhysicalWindowOutsideFar432
