import ActualOrdinaryJointPhysicalGaugeZ432
import ActualOrdinaryJointCompletedQ432

/-! All true ordinary positive Gram row values kill the actual
fine gauge direction: signed physical gradient reindex, closed
unit plaquette, cumulative ell on zero curvature, and one true
centered Z1. No separate arbitrary row Ward. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinarySignedSiteStep432 (center x:Paper.Lattice N)
    (h:ActualOrdinaryStationaryChannel)(i:Fin 4):
    actualOrdinarySignedSite center h (x+Paper.unitStep i)=
      (if h.2 i then actualOrdinarySignedSite center h x+Paper.unitStep (h.1 i)
       else actualOrdinarySignedSite center h x-Paper.unitStep (h.1 i)):=by
  funext j
  by_cases hj:j=h.1 i
  · subst j
    by_cases hi:h.2 i <;>
      simp [actualOrdinarySignedSite,Paper.unitStep,Pi.add_apply,Pi.sub_apply,hi] <;> ring
  · have hne:h.1.symm j≠i:=fun e=>hj (by rw [←e,Equiv.apply_symm_apply])
    by_cases hi:h.2 i <;>
      simp [actualOrdinarySignedSite,Paper.unitStep,Pi.add_apply,Pi.sub_apply,hi,hne,hj]

/-- True signed stored predecessor action on physical gradient.
Negative link convention is required for the gauge identity. -/
theorem actualOrdinarySignedRfine432 (center:Paper.Lattice N)
    (h:ActualOrdinaryStationaryChannel)(u:ActualJointGaugeSite432 N→ℝ):
    actualOrdinarySignedPotential center h (actualOrdinaryJointRfine432 u)=
      actualOrdinaryJointRfine432 (fun p=>u (actualOrdinarySignedSite center h p.1,p.2)):=by
  funext e
  unfold actualOrdinarySignedPotential actualOrdinaryJointRfine432
  rw [actualOrdinarySignedSiteStep432]
  by_cases hi:h.2 e.1.2
  · simp [hi]
  · simp [hi,sub_add_cancel]
    ring

theorem actualOrdinaryStationaryPlaquetteClosed432 (x:Paper.Lattice N)(p:HistTwo):
    actualOccupiedPaperRouteEnd x (actualOrdinaryStationaryPlaquette p)=x:=by
  simp [actualOrdinaryStationaryPlaquette,actualOccupiedPaperRouteEnd,actualOccupiedPaperEnd]
  abel

theorem actualOrdinaryStationaryF1Gauge432 (u:ActualJointGaugeSite432 N→ℝ):
    actualOrdinaryStationaryF1 (actualOrdinaryJointRfine432 u)=0:=by
  funext e
  unfold actualOrdinaryStationaryF1
  rw [actualOrdinaryRfinePathTelescopes432,actualOrdinaryStationaryPlaquetteClosed432,sub_self]
  rfl

theorem actualOrdinaryStationaryEll0Zero432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):
    actualOrdinaryStationaryEll0 (N:=N) gaugeHs row 0=0:=by
  funext e
  simp [actualOrdinaryStationaryEll0]

theorem actualOrdinaryJointPositiveRowsGauge432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (u:ActualJointGaugeSite432 N→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointPositiveRow432 gaugeHs step row data cutF read
      (actualOrdinaryJointRtot432 step data cutF read u)=0:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  funext r
  rcases r with ⟨h,p⟩|b
  · rcases p with p|p
    · simp [actualOrdinaryJointPositiveRow432,actualOrdinaryJointRtot432,
        actualOrdinarySignedRfine432,actualOrdinaryStationaryF1Gauge432]
    · simp [actualOrdinaryJointPositiveRow432,actualOrdinaryJointRtot432,
        actualOrdinarySignedRfine432,actualOrdinaryStationaryF1Gauge432,
        actualOrdinaryStationaryEll0Zero432]
  · unfold actualOrdinaryJointPositiveRow432
    rw [actualOrdinaryJointZGaugeFromActual432 step hNM cutC cutF lift r0 σ hcover read u]
    simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointPositiveRowsGauge432
