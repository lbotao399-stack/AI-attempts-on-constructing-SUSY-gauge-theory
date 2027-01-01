import ActualOldNativeSignedAverageEntryCap432
import ActualOldNativeC3FromDefectDifferentiable432
import ActualHistoryUniformBoxCauchyShrink432

/-! Upper bound for the literal Cpre (zero gamma term) and its
complex Fréchet derivative on a half-box. Same actual gauge
three-form source, without assuming holomorphic star alone. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set

theorem actualOldNativeCpreEntryCap432(F:HistMomentum→Matrix HistTwo HistTwo ℂ)
    (w M:ℝ)(hw:0≤w)(hM:0≤M)
    (hB:∀p∈actualHistoryComplexBox432 w,∀I J,‖histDoubleBianchiLift F p I J‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(a b:HistFace 3):
    ‖actualC3FromDefect F 0 p a b‖≤Real.exp (6*w)*M:=by
  let B:=histDoubleBianchiLift F
  let R:=histOrdinaryRealSym B
  let H:=histHermitianSym R
  have hR:∀q∈actualHistoryComplexBox432 w,∀i j,‖R q i j‖≤M:=by
    intro q hq i j
    unfold R histOrdinaryRealSym
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.map_apply,smul_eq_mul,norm_mul,norm_div,norm_one,
      Complex.norm_natCast,norm_star]
    have hh:‖B q i j+star (B (fun k=>-star (q k)) i j)‖≤M+M:=
      (norm_add_le _ _).trans (add_le_add (hB q hq i j)
        (by rw [norm_star];exact hB _ (actualOldNativeConjNegBox432 w q hq) i j))
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by norm_num <;> ring)
  have hH:∀q∈actualHistoryComplexBox432 w,∀i j,‖H q i j‖≤M:=by
    intro q hq i j
    have hneg:(-q)∈actualHistoryComplexBox432 w:=by intro i;simpa using hq i
    unfold H histHermitianSym
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,smul_eq_mul,norm_mul,norm_div,norm_one,
      Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hR q hq i j)
      (hR (-q) hneg j i))) (by positivity)).trans_eq (by norm_num <;> ring)
  have h:=actualOldNativeSignedAverageEntryCap432 3 H w M hw hM hH p hp a b
  unfold actualC3FromDefect
  simp only [Complex.ofReal_zero,zero_smul,add_zero]
  exact h.trans_eq (by norm_num)

theorem actualOldNativeDifferentiableBoxFDerivCap432
    (f:HistMomentum→ℂ)(w M:ℝ)(hw:0<w)(hM:0≤M)
    (hA:∀p∈actualHistoryComplexBox432 w,DifferentiableAt ℂ f p)
    (hB:∀p∈actualHistoryComplexBox432 w,‖f p‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (w/2)):
    ‖fderiv ℂ f p‖≤8*M/w:=by
  have hsub:=actualHistorySmallBallInside432 w hw p hp
  have hd:DifferentiableOn ℂ f (Metric.ball p (w/4)):=by
    intro q hq
    exact (hA q (hsub hq)).differentiableWithinAt
  have hp0:p∈actualHistoryComplexBox432 w:=hsub (Metric.mem_ball_self (by positivity))
  have hm:MapsTo f (Metric.ball p (w/4)) (Metric.closedBall (f p) (2*M)):=by
    intro q hq
    change dist (f q) (f p)≤2*M
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hB q (hsub hq),hB p hp0])
  have hb:=Complex.norm_fderiv_le_div_of_mapsTo_ball hd hm (by positivity:0<w/4)
  calc
    _≤2*M/(w/4):=hb
    _=_:=by ring

theorem actualOldNativeCpreDerivativeCap432(F:HistMomentum→Matrix HistTwo HistTwo ℂ)
    (w M:ℝ)(hw:0<w)(hM:0≤M)
    (hA:∀I J,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I J) (actualHistoryComplexBox432 w))
    (hB:∀p∈actualHistoryComplexBox432 w,∀I J,‖histDoubleBianchiLift F p I J‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (w/2))(a b:HistFace 3):
    ‖fderiv ℂ (fun q=>actualC3FromDefect F 0 q a b) p‖≤8*(Real.exp (6*w)*M)/w:=
  actualOldNativeDifferentiableBoxFDerivCap432 _ w _ hw (by positivity)
    (fun p hp=>actualOldNativeC3FromDefectDifferentiable432 F 0 w hA p hp a b)
    (fun p hp=>actualOldNativeCpreEntryCap432 F w M hw.le hM hB p hp a b) p hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeCpreDerivativeCap432
