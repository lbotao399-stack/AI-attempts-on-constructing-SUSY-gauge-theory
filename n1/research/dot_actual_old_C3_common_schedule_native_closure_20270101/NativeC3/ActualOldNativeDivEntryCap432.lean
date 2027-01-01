import ActualOldNativeDivUniformDenomInvBound432
import ActualHistoryUniformBoxCauchyShrink432
import ActualHistoryMomentumPartialAnalytic432

/-! Quantitative actual removable Laurent coordinate division.
Each genuine division spends one factor two of the original box
width. Same fixed before-L denominator inverse and Cauchy bound. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set MeasureTheory

theorem actualOldNativePartialCoordinateNorm432(i:Fin 4):
    ‖actualHistCoordinateSingle432 i 1‖≤1:=by
  rw [pi_norm_le_iff_of_nonneg (by norm_num:0≤(1:ℝ))]
  intro j
  by_cases h:j=i
  · subst j;simp [actualHistCoordinateSingle432]
  · simp [actualHistCoordinateSingle432,Pi.single_eq_of_ne h]

theorem actualOldNativeDivEntryCap432
    (ε:ℤ)(hε:ε=1∨ε= -1)(f:HistMomentum→ℂ)(i:Fin 4)
    (w M C:ℝ)(hw:0<w)(hw1:w≤1/100)(hM:0≤M)(hC:0≤C)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤C)
    (hA:∀q∈actualHistoryComplexBox432 w,AnalyticAt ℂ f q)
    (hB:∀q∈actualHistoryComplexBox432 w,‖f q‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (w/2)):
    ‖histAnalyticDiv ε i f p‖≤(8*C/w)*M:=by
  have hw2:0<w/2:=by positivity
  have hwπ:w/2<Real.pi:=by linarith [Real.pi_gt_three]
  have hDom:=actualHistoryExteriorPhysicalBoxDomain432 (w/2) hw2 hwπ
  have hsmall:∀q∈actualHistoryComplexBox432 (w/2),q∈actualHistoryComplexBox432 w:=
    fun q hq=>actualOldNativeThinBoxMono432 _ _ (by linarith) q hq
  have hPart:∀q∈actualHistoryComplexBox432 (w/2),‖histMomentumPartial f i q‖≤8*M/w:=by
    intro q hq
    rw [actualHistoryMomentumPartialFDeriv432 f q i (hA q (hsmall q hq)).differentiableAt]
    calc
      _≤‖fderiv ℂ f q‖*‖actualHistCoordinateSingle432 i 1‖:=(fderiv ℂ f q).le_opNorm _
      _≤(8*M/w)*1:=mul_le_mul (actualHistoryUniformFDerivBound432 f w M hw hM hA hB q hq)
        (actualOldNativePartialCoordinateNorm432 i) (norm_nonneg _) (by positivity)
      _=_:=by ring
  have hInt:‖∫ t in (0:ℝ)..1,histMomentumPartial f i (histMomentumLine p i t)‖≤8*M/w:=by
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=1) (f:=fun t=>histMomentumPartial f i (histMomentumLine p i t))
      (fun t ht=>hPart _ (hDom.line p hp i t (uIoc_subset_uIcc ht)))
    simpa using h
  have hpN:‖p‖≤6:=by
    rw [pi_norm_le_iff_of_nonneg (by norm_num:0≤(6:ℝ))]
    exact actualOldNativeThinBoxNorm432 (w/2) (by linarith) p hp
  unfold histAnalyticDiv
  rw [div_eq_mul_inv,norm_mul]
  exact (mul_le_mul hInt (hDen ε hε i p hpN) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeDivEntryCap432
