import ActualOldFrameGradientGauge432
import ActualOldFrameCompletedProjectorCore432

/-! Literal actual completed physical frame Y common-root
rotation, using actual I+P identity mean completion. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldFrameMeanMatrixRead432(z:FrameVec I)(p:FrameSlot I):
    (frameMeanMatrix *ᵥ z) p=(∑x:I,z (x,p.2))/(Fintype.card I:ℝ):=by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp [frameMeanMatrix,←Finset.mul_sum,div_eq_mul_inv,mul_comm]

theorem actualOldFrameMeanGaugeCommute432(u:SU2)(z:FrameVec I):
    frameMeanMatrix *ᵥ actualOldFrameLogGauge432 u z=
      actualOldFrameLogGauge432 u (frameMeanMatrix *ᵥ z):=by
  funext p
  rw [actualOldFrameMeanMatrixRead432]
  unfold actualOldFrameLogGauge432 actualOldRootColorRotate432
  simp only [actualOldFrameMeanMatrixRead432]
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem actualOldFramePGaugeCommute432(u:SU2)(z:FrameVec I):
    frameP *ᵥ actualOldFrameLogGauge432 u z=actualOldFrameLogGauge432 u (frameP *ᵥ z):=by
  rw [frameP_eq,Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.one_mulVec,
    actualOldFrameMeanGaugeCommute432]
  exact (actualOldFrameLogGaugeLinear432 u).map_sub _ _ |>.symm

theorem actualOldFrameComplementGaugeCommute432(u:SU2)(z:FrameVec I):
    (1-frameP) *ᵥ actualOldFrameLogGauge432 u z=
      actualOldFrameLogGauge432 u ((1-frameP) *ᵥ z):=by
  rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.one_mulVec,actualOldFramePGaugeCommute432]
  exact (actualOldFrameLogGaugeLinear432 u).map_sub _ _ |>.symm

variable {n:ℕ}[NeZero n]{J:Type}[Fintype J]

def actualFrameY (Ubar:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):FrameVec I:=
  (Fintype.card I:ℝ) •
    (frameP *ᵥ actualFrameGradient Ubar W a (frameP *ᵥ z))+
      (1-frameP)*ᵥz

theorem actualOldOriginalFrameYGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (W:ActualFramePairRoutes n I J)(z:FrameVec I)
    (hpre:∀i,endSigned W.root (W.preliminary i)=W.site i)
    (hpair:∀i j o,endSigned (W.site i) (W.pair i j o)=W.site j)
    (hd:DifferentiableAt ℝ (fun z'=>actualFrameObjective (actualOldJetGaugeField432 g U) W
      (actualOldFrameInputGauge432 g a) z') (actualOldFrameLogGauge432 (g W.root) (frameP *ᵥ z))):
    actualFrameY (actualOldJetGaugeField432 g U) W (actualOldFrameInputGauge432 g a)
      (actualOldFrameLogGauge432 (g W.root) z)=actualOldFrameLogGauge432 (g W.root) (actualFrameY U W a z):=by
  unfold actualFrameY
  rw [actualOldFramePGaugeCommute432,actualOldOriginalFrameGradientGauge432 g U a W (frameP *ᵥ z) hpre hpair hd,
    actualOldFramePGaugeCommute432,actualOldFrameComplementGaugeCommute432]
  let R:=actualOldFrameLogGaugeLinear432 (I:=I) (g W.root)
  change _=R ((Fintype.card I:ℝ) • (frameP *ᵥ actualFrameGradient U W a (frameP *ᵥ z))+(1-frameP)*ᵥz)
  rw [R.map_add,R.map_smul]
  rfl

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOriginalFrameYGauge432
