import ActualOldFrameLogGaugeLinear432
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Actual original finite stationary gradient from literal
objective. Native covariance on the true differentiable
physical germ, actual same common-root color rotation. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][DecidableEq I][Fintype J]

def actualFrameGradient (Ubar:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):FrameVec I:=
  fun i=>fderiv ℝ (fun z'=>actualFrameObjective Ubar W a z') z (Pi.single i 1)

theorem actualOldFrameGradientRead432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z b:FrameVec I):
    fderiv ℝ (fun z'=>actualFrameObjective U W a z') z b=
      ∑p:FrameSlot I,b p*actualFrameGradient U W a z p:=by
  have h:b=∑p:FrameSlot I,b p • Pi.single p 1:=by
    funext p
    simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  conv_lhs => rw [h]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul]
  rfl

theorem actualOldFrameObjectiveFDerivGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (W:ActualFramePairRoutes n I J)(z b:FrameVec I)
    (hpre:∀i,endSigned W.root (W.preliminary i)=W.site i)
    (hpair:∀i j o,endSigned (W.site i) (W.pair i j o)=W.site j)
    (hd:DifferentiableAt ℝ (fun z'=>actualFrameObjective (actualOldJetGaugeField432 g U) W
      (actualOldFrameInputGauge432 g a) z') (actualOldFrameLogGauge432 (g W.root) z)):
    fderiv ℝ (fun z'=>actualFrameObjective (actualOldJetGaugeField432 g U) W (actualOldFrameInputGauge432 g a) z')
      (actualOldFrameLogGauge432 (g W.root) z) (actualOldFrameLogGauge432 (g W.root) b)=
    fderiv ℝ (fun z'=>actualFrameObjective U W a z') z b:=by
  let R:=actualOldFrameLogGaugeCLM432 (I:=I) (g W.root)
  let F:=fun z'=>actualFrameObjective (actualOldJetGaugeField432 g U) W
      (actualOldFrameInputGauge432 g a) z'
  have he:F ∘ R=fun z'=>actualFrameObjective U W a z':=by
    funext z'
    exact actualOldActualFrameObjectiveGauge432 g U a W z' hpre hpair
  have hh:HasFDerivAt F (fderiv ℝ F (R z)) (R z):=hd.hasFDerivAt
  have hr:=R.hasFDerivAt (x:=z)
  have hcomp:HasFDerivAt (F ∘ R) ((fderiv ℝ F (R z)).comp R) z:=hh.comp z hr
  rw [he] at hcomp
  have hc:=congrArg (fun T:FrameVec I→L[ℝ]ℝ=>T b) hcomp.fderiv
  exact hc.symm

theorem actualOldOriginalFrameGradientGauge432(g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (W:ActualFramePairRoutes n I J)(z:FrameVec I)
    (hpre:∀i,endSigned W.root (W.preliminary i)=W.site i)
    (hpair:∀i j o,endSigned (W.site i) (W.pair i j o)=W.site j)
    (hd:DifferentiableAt ℝ (fun z'=>actualFrameObjective (actualOldJetGaugeField432 g U) W
      (actualOldFrameInputGauge432 g a) z') (actualOldFrameLogGauge432 (g W.root) z)):
    actualFrameGradient (actualOldJetGaugeField432 g U) W (actualOldFrameInputGauge432 g a)
      (actualOldFrameLogGauge432 (g W.root) z)=actualOldFrameLogGauge432 (g W.root)
        (actualFrameGradient U W a z):=by
  funext p
  let R:=g W.root
  let b:=actualOldFrameLogGauge432 R⁻¹ (Pi.single p 1)
  have hh:=actualOldFrameObjectiveFDerivGauge432 g U a W z b hpre hpair hd
  change fderiv ℝ (fun z'=>actualFrameObjective (actualOldJetGaugeField432 g U) W
    (actualOldFrameInputGauge432 g a) z') (actualOldFrameLogGauge432 R z)
      (actualOldFrameLogGauge432 R (actualOldFrameLogGauge432 R⁻¹ (Pi.single p 1)))=
    fderiv ℝ (fun z'=>actualFrameObjective U W a z') z b at hh
  rw [actualOldFrameLogGaugeInverse432] at hh
  change fderiv ℝ (fun z'=>actualFrameObjective (actualOldJetGaugeField432 g U) W
    (actualOldFrameInputGauge432 g a) z') (actualOldFrameLogGauge432 R z) (Pi.single p 1)=_
  rw [hh,actualOldFrameGradientRead432]
  rw [Fintype.sum_prod_type]
  have hzero:∀i:I,i≠p.1→
      ∑c:Fin 3,b (i,c)*actualFrameGradient U W a z (i,c)=0:=by
    intro i hi
    apply Finset.sum_eq_zero
    intro c _
    have h1:∀k:Fin 3,(Pi.single p (1:ℝ):FrameVec I) (i,k)=0:=by
      intro k
      have h:(i,k)≠p:=fun he=>hi (congrArg Prod.fst he)
      simp [Pi.single_apply,h]
    simp [b,actualOldFrameLogGauge432,actualOldRootColorRotate432,h1]
  rw [Finset.sum_eq_single p.1]
  · unfold b actualOldFrameLogGauge432 actualOldRootColorRotate432
    apply Finset.sum_congr rfl
    intro c _
    have he:∑k:Fin 3,adjColor R⁻¹ c k*(Pi.single p (1:ℝ):FrameVec I) (p.1,k)=adjColor R⁻¹ c p.2:=by
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro k _ hk
        have h:(p.1,k)≠p:=fun he=>hk (congrArg Prod.snd he)
        simp [Pi.single_apply,h]
      · simp
    rw [he]
    congr 1
    have hh:=congrArg (fun A:Mat3=>Complex.re (A c p.2)) (adjoint_inverse R)
    simpa [adMatrix,Matrix.star_apply] using hh
  · intro i _ hi
    exact hzero i hi
  · simp

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOriginalFrameGradientGauge432
