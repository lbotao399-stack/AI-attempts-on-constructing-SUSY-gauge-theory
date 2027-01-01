import ActualOldFramePairMatrixGauge432

/-! Exact original stationary finite objective at same actual
ordered table, not generic re-fit. Root color acts on every
undressed log frame identically; site-dependent input rotation. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Fintype J]
def actualFrameObjective (Ubar:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹*
    ∑x:I,∑u:I,∑o:J,W.weight o*
      (1-(1/2:ℝ)*traceReal
        (actualFrameExp (fun c=>z (x,c))*actualFramePairMatrix Ubar W a x u o*
         actualFrameExp (fun c=>-z (u,c))))

def actualOldFrameLogGauge432(r:SU2)(z:FrameVec I):FrameVec I:=
  fun p=>actualOldRootColorRotate432 r (fun c=>z (p.1,c)) p.2

set_option maxHeartbeats 1200000 in
theorem actualOldActualFrameObjectiveGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (W:ActualFramePairRoutes n I J)(z:FrameVec I)
    (hpre:∀i,endSigned W.root (W.preliminary i)=W.site i)
    (hpair:∀i j o,endSigned (W.site i) (W.pair i j o)=W.site j):
    actualFrameObjective (actualOldJetGaugeField432 g U) W (actualOldFrameInputGauge432 g a)
      (actualOldFrameLogGauge432 (g W.root) z)=actualFrameObjective U W a z:=by
  unfold actualFrameObjective
  apply congrArg (fun t:ℝ=>((Fintype.card I:ℝ)^2)⁻¹*t)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro o _
  simp only [actualOldFrameLogGauge432,actualOldRootColorRotateNeg432,
    actualOldFrameExpGauge432,actualOldFramePairMatrixGauge432 g U a W x u o hpre hpair]
  let F:=fundamental (g W.root)
  let R:=fundamental (g W.root)⁻¹
  let A:=actualFrameExp (fun c=>z (x,c))
  let B:=actualFramePairMatrix U W a x u o
  let C:=actualFrameExp (fun c=>-z (u,c))
  have hRF:R*F=1:=actualOldFundProductInv432 (g W.root)
  have he:(F*A*R)*(F*B*R)*(F*C*R)=F*(A*B*C)*R:=by
    rw [show (F*A*R)*(F*B*R)*(F*C*R)=F*A*(R*F)*B*(R*F)*C*R by noncomm_ring,hRF,mul_one,mul_one]
    noncomm_ring
  have ht:traceReal (F*(A*B*C)*R)=traceReal (A*B*C):=by
    unfold traceReal
    rw [Matrix.trace_mul_comm,←mul_assoc,hRF,one_mul]
  change W.weight o*(1-(1/2:ℝ)*traceReal ((F*A*R)*(F*B*R)*(F*C*R)))=
    W.weight o*(1-(1/2:ℝ)*traceReal (A*B*C))
  rw [he,ht]

theorem actualOldOrderedFrameObjectiveGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I):
    actualFrameObjective (actualOldJetGaugeField432 g U) (actualOrderedFrameTable r lift σ)
      (actualOldFrameInputGauge432 g a) (actualOldFrameLogGauge432 (g r) z)=
      actualFrameObjective U (actualOrderedFrameTable r lift σ) a z:=by
  apply actualOldActualFrameObjectiveGauge432
  · intro i
    exact actualOrderedRouteEndpoint r σ (lift i)
  · intro i j o
    exact actualOrderedRelativeEndpoint r o (lift i) (lift j)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedFrameObjectiveGauge432
