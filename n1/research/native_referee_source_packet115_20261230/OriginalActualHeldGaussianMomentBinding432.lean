import OriginalActualSelectedHigherScoreSource432
import XuGap.OriginalSelectedGaussianScoreMoment944

/-! Actual selected score L² on the same real comparison Gaussian.
The sole scalar rescaling is Reβ/y; no new sampled coordinates. -/
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ENNReal
namespace XuGap.OriginalActualHeldGaussianMomentBinding432
open OriginalActualHeldBellScore432 OriginalActualSelectedHigherScoreSource432
open OriginalActualHeldScorePrice432
variable {I:Type} [Fintype I] [DecidableEq I]
theorem real_comparison_covariance (C Q:Matrix I I ℝ) (sc K:ℝ)
    (hsc:0<sc) (hQ:Q.PosDef) (hC:Q*C=1)
    (hcap:(K • (1:Matrix I I ℝ)-C).PosSemidef):
    (sc • Q).PosDef ∧ (sc • Q)*(sc⁻¹ • C)=1 ∧
      ((sc⁻¹*K) • (1:Matrix I I ℝ)-sc⁻¹ • C).PosSemidef:=by
  refine ⟨hQ.smul hsc,?_,?_⟩
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,hC,mul_inv_cancel₀ hsc.ne',one_smul]
  · simpa [smul_sub,smul_smul] using hcap.smul (inv_nonneg.mpr hsc.le)

theorem actual_higher_score_same_Gaussian_LTwo (A:Set (I→ℝ)) (F:ℕ→(I→ℝ)→ℂ)
    (C Q:Matrix I I ℝ) (sc K B:ℝ) (n:ℕ)
    (hsc:0<sc) (hK:0<K) (hB:1≤B)
    (hQ:Q.PosDef) (hC:Q*C=1) (hcap:(K • (1:Matrix I I ℝ)-C).PosSemidef)
    (hA:MeasurableSet A) (hF:∀ i,0 < i→i≤n→Measurable (F i))
    (h:∀ z∈A,∀ i,0 < i→i≤n→‖F i z‖≤B*(1+energy z)):
    let S:=((bell n).length:ℝ)*B^n
    (∫⁻ z,ENNReal.ofReal (‖protectedBell A F n z‖^2)
      ∂originalGaussianMeasure944 (sc • Q))≤
       ENNReal.ofReal (S^2*((2*n).factorial:ℝ)*
       (4*(1+sc⁻¹*K)*((Fintype.card I:ℝ)+1))^(2*n)*Real.exp (3/4)):=by
  dsimp only
  obtain ⟨hp,hi,hc⟩:=real_comparison_covariance C Q sc K hsc hQ hC hcap
  have hs:=actual_higher_score_supplier A F n B hB hA hF h
  dsimp only at hs
  exact originalSelectedGaussianScoreLTwo944 (sc⁻¹ • C) (sc • Q)
    (mul_pos (inv_pos.mpr hsc) hK) hs.1 hp hi hc n
    (fun z=>‖protectedBell A F n z‖) hs.2.2.2

/-- The true selected marginal of the full original covariance, not
conditioning on unused coordinates. -/
theorem actual_selected_marginal_score_LTwo {ι:Type} [Fintype ι] [DecidableEq ι]
    (A:Set (I→ℝ)) (F:ℕ→(I→ℝ)→ℂ)
    (C:Matrix ι ι ℝ) (e:I↪ι) (y a0 K B:ℝ) (n:ℕ)
    (hy:0<y) (ha:0<a0) (hK:0<K) (hB:1≤B)
    (hC:C.PosDef) (hcap:(K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (hA:MeasurableSet A) (hF:∀ i,0 < i→i≤n→Measurable (F i))
    (h:∀ z∈A,∀ i,0 < i→i≤n→‖F i z‖≤B*(1+energy z)):
    let D:=(y/a0) • C.submatrix e e
    let S:=((bell n).length:ℝ)*B^n
    (∫⁻ z,ENNReal.ofReal (‖protectedBell A F n z‖^2)
      ∂originalGaussianMeasure944 D⁻¹)≤
        ENNReal.ofReal (S^2*((2*n).factorial:ℝ)*
        (4*(1+(y/a0)*K)*((Fintype.card I:ℝ)+1))^(2*n)*Real.exp (3/4)):=by
  dsimp only
  obtain ⟨_,hcap',hq,hqC⟩:=originalSelectedRealCovariance944 C hC hcap hy ha e
  have hs:=actual_higher_score_supplier A F n B hB hA hF h
  dsimp only at hs
  exact originalSelectedGaussianScoreLTwo944 _ _
    (mul_pos (div_pos hy ha) hK) hs.1 hq hqC hcap' n
    (fun z=>‖protectedBell A F n z‖) hs.2.2.2

end XuGap.OriginalActualHeldGaussianMomentBinding432
#print axioms XuGap.OriginalActualHeldGaussianMomentBinding432.real_comparison_covariance
#print axioms XuGap.OriginalActualHeldGaussianMomentBinding432.actual_higher_score_same_Gaussian_LTwo
#print axioms XuGap.OriginalActualHeldGaussianMomentBinding432.actual_selected_marginal_score_LTwo
