import ActualOldFrameYGauge432

/-! Literal actual completed Y Jacobian and physical directional
derivative. Same actual frame objective/geometry. Only true
local differentiability and covariance germs are inputs. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def actualFrameJacobian (Ubar:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):Matrix (FrameSlot I) (FrameSlot I) ℝ:=
  fun i j=>(fderiv ℝ (fun z'=>actualFrameY Ubar W a z') z (Pi.single j 1)) i

def actualFrameInputDerivative (Ubar:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):Matrix (FrameSlot I) (Link n×Fin 3) ℝ:=
  fun i j=>(fderiv ℝ (fun a'=>actualFrameY Ubar W a' z) a (Pi.single j 1)) i

theorem actualOldFrameJacobianAction432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z b:FrameVec I):
    actualFrameJacobian U W a z *ᵥ b=(fderiv ℝ (fun z'=>actualFrameY U W a z') z) b:=by
  have hb:b=∑p:FrameSlot I,b p • Pi.single p 1:=by
    funext p
    simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  conv_rhs => rw [hb]
  rw [map_sum]
  funext p
  simp [actualFrameJacobian,Matrix.mulVec,dotProduct,Finset.sum_apply,map_smul,Pi.smul_apply,
    smul_eq_mul,mul_comm]

theorem actualOldFrameJacobianGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (W:ActualFramePairRoutes n I J)(z b:FrameVec I)
    (hd:DifferentiableAt ℝ (fun z'=>actualFrameY U W a z') z)
    (hd':DifferentiableAt ℝ (fun z'=>actualFrameY (actualOldJetGaugeField432 g U) W
      (actualOldFrameInputGauge432 g a) z') (actualOldFrameLogGauge432 (g W.root) z))
    (he:∀ᶠ z' in nhds z,
      actualFrameY (actualOldJetGaugeField432 g U) W (actualOldFrameInputGauge432 g a)
        (actualOldFrameLogGauge432 (g W.root) z')=actualOldFrameLogGauge432 (g W.root) (actualFrameY U W a z')):
    actualFrameJacobian (actualOldJetGaugeField432 g U) W (actualOldFrameInputGauge432 g a)
      (actualOldFrameLogGauge432 (g W.root) z) *ᵥ actualOldFrameLogGauge432 (g W.root) b=
      actualOldFrameLogGauge432 (g W.root) (actualFrameJacobian U W a z *ᵥ b):=by
  let R:=actualOldFrameLogGaugeCLM432 (I:=I) (g W.root)
  let F:=fun z'=>actualFrameY U W a z'
  let G:=fun z'=>actualFrameY (actualOldJetGaugeField432 g U) W (actualOldFrameInputGauge432 g a) z'
  have hF:HasFDerivAt F (fderiv ℝ F z) z:=hd.hasFDerivAt
  have hG:HasFDerivAt G (fderiv ℝ G (R z)) (R z):=hd'.hasFDerivAt
  have hR:=R.hasFDerivAt (x:=z)
  have hRG:=hG.comp z hR
  have hRF:=R.hasFDerivAt (x:=F z) |>.comp z hF
  have hh:HasFDerivAt (R ∘ F) ((fderiv ℝ G (R z)).comp R) z:=
    hRG.congr_of_eventuallyEq (by exact he.mono fun t ht=>ht.symm)
  have h:=congrArg (fun T:FrameVec I→L[ℝ]FrameVec I=>T b) (hh.unique hRF)
  rw [actualOldFrameJacobianAction432,actualOldFrameJacobianAction432]
  exact h

theorem actualOldFrameInputGaugeSmul432(g:Site n→SU2)(t:ℝ)(b:ActualFrameInput n):
    actualOldFrameInputGauge432 g (t • b)=t • actualOldFrameInputGauge432 g b:=by
  funext p
  simp only [actualOldFrameInputGauge432,actualOldRootColorRotate432,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem actualOldFrameDirectionalInputGauge432(g:Site n→SU2)(U:Config n)(b:ActualFrameInput n)
    (W:ActualFramePairRoutes n I J)(z:FrameVec I)(d:FrameVec I)
    (hd:HasDerivAt (fun t:ℝ=>actualFrameY U W (t • b) z) d 0)
    (he:∀ᶠ t in nhds (0:ℝ),actualFrameY (actualOldJetGaugeField432 g U) W
        (t • actualOldFrameInputGauge432 g b) (actualOldFrameLogGauge432 (g W.root) z)=
      actualOldFrameLogGauge432 (g W.root) (actualFrameY U W (t • b) z)):
    HasDerivAt (fun t:ℝ=>actualFrameY (actualOldJetGaugeField432 g U) W
      (t • actualOldFrameInputGauge432 g b) (actualOldFrameLogGauge432 (g W.root) z))
      (actualOldFrameLogGauge432 (g W.root) d) 0:=by
  let R:=actualOldFrameLogGaugeCLM432 (I:=I) (g W.root)
  have hR:=R.hasFDerivAt (x:=actualFrameY U W ((0:ℝ) • b) z)
  have h:HasDerivAt (fun t:ℝ=>R (actualFrameY U W (t • b) z)) (R d) 0:=hR.comp_hasDerivAt (0:ℝ) hd
  exact h.congr_of_eventuallyEq he

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameJacobianGauge432
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameDirectionalInputGauge432
