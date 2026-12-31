import ActualOrdinaryJointPairXFromActual432

/-! Literal actual X0 Rtot=I from physical gradient telescoping
through actual complete signed pair path, actual central member
and the same weighted J-fold Qbox samples. No assumed numerical
X gauge equation or root-centered path bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinaryRfinePathTelescopes432
    (u:ActualJointGaugeSite432 N→ℝ)(c:Fin 3)(x:Paper.Lattice N)(p:List Step):
    actualStationaryLinearPathIntegral (actualOrdinaryJointRfine432 u) c x p=
      u (x,c)-u (actualOccupiedPaperRouteEnd x p,c):=by
  induction p generalizing x with
  | nil=>simp [actualStationaryLinearPathIntegral,actualOccupiedPaperRouteEnd]
  | cons s p ih=>
    simp only [actualStationaryLinearPathIntegral,actualOccupiedPaperRouteEnd,ih]
    rcases s with j|j
    · simp [actualOrdinaryJointRfine432,actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd] <;> ring
    · have hx:x-Paper.unitStep j+Paper.unitStep j=x:=sub_add_cancel _ _
      simp [actualOrdinaryJointRfine432,actualOccupiedPaperPositiveRead,actualOccupiedPaperEnd,hx] <;> ring

def actualOrdinaryUniformPatchGaugeMean432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(u:ActualJointGaugeSite432 N→ℝ)
    (y:Paper.Lattice M)(c:Fin 3):ℝ:=
  (∑i:I,u (actualStationaryNativeCenterEquiv N step.L cutF ((data.patch y).site i),c))/
    (Fintype.card I:ℝ)

/-- Actual physical uniform pair average on Rfine u. Every true
ordered path ends at the actual other patch member. -/
theorem actualOrdinaryPairAverageGauge432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (C:∀y,ActualFrameRouteCertificate (data.patch y))
    (cutF:Paper.Lattice N)(u:ActualJointGaugeSite432 N→ℝ)
    (y:Paper.Lattice M)(i:I)(c:Fin 3):
    actualOrdinaryJointPairAverage432 step data cutF (actualOrdinaryJointRfine432 u) y i c=
      u (actualStationaryNativeCenterEquiv N step.L cutF ((data.patch y).site i),c)-
      actualOrdinaryUniformPatchGaugeMean432 step data cutF u y c:=by
  have hpath:∀j:I,∀o:FrameOrder,
      actualOccupiedPaperRouteEnd
        (actualStationaryNativeCenterEquiv N step.L cutF ((data.patch y).site i))
        ((data.patch y).pair i j o)=
      actualStationaryNativeCenterEquiv N step.L cutF ((data.patch y).site j):=by
    intro j o
    rw [←actualStationaryNativeCenter_route,(C y).pairEnds]
  unfold actualOrdinaryJointPairAverage432 actualOrdinaryUniformPatchGaugeMean432
  simp_rw [actualOrdinaryRfinePathTelescopes432,hpath,Finset.sum_const,nsmul_eq_mul,
    mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [actualFrameOrderWeightActual432]
  field_simp [hp]
  ring

/-- X0 on the actual gauge direction, using true data constructor
and actual central-cell member equality. -/
theorem actualOrdinaryJointXGaugeFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (u:ActualJointGaugeSite432 N→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointXAction432 step data cutF read
      (actualOrdinaryJointRtot432 step data cutF read u)=u:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  let C:∀y,ActualFrameRouteCertificate (data.patch y):=
    fun y=>actualOrderedFrameRouteCertificate (actualOrdinaryNativeRoot step hNM cutC y) lift (σ y)
  rw [actualOrdinaryJointPairXFromActual432 step hNM cutC cutF lift r0 σ hcover hroot read]
  funext e
  unfold actualOrdinaryJointPairX432 actualOrdinaryJointPairMean432
  simp only [actualOrdinaryJointRtot432,Sum.elim_inl,Sum.elim_inr,neg_neg]
  simp_rw [actualOrdinaryPairAverageGauge432 step data C cutF u]
  rw [read.hmember]
  simp_rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_sub,←mul_assoc]
  have hmass:(1/(step.L:ℝ)^(4*step.J))*
      (Fintype.card (ActualFirstVariableOffsetChoice step.L step.J):ℝ)=1:=by
    have h:=actualFirstRecordOffsetWeight432 (L:=step.L) (J:=step.J) step.hL
    simpa [Finset.sum_const,nsmul_eq_mul,mul_comm] using h
  rw [hmass,one_mul]
  unfold actualOrdinaryJointQbox432
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointXGaugeFromActual432
