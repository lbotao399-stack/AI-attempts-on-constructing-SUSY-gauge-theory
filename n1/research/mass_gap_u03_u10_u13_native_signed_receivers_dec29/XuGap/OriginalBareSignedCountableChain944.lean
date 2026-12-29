import XuGap.OriginalBareSignedCoefficientChain944
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact countable signed source exchange on the SAME original
normalized BareChain. Absolute L1 budget is the original coefficient
budget; all equality through conditional terminal integrals is AE.
No nonlinear logarithm or exponential is interchanged with this
signed map. -/
noncomputable section
namespace XuGap.MagneticGrid
open MeasureTheory Filter
open scoped ENNReal NNReal
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
variable {n m:ℕ}
local instance (n:ℕ):IsProbabilityMeasure (linkMeasure n):=by unfold linkMeasure; infer_instance

/-- A summable absolute integral budget gives a common almost-everywhere
summable nonnegative roster. -/
theorem originalSignedAEPositiveSum944 {X:Type} [MeasurableSpace X] (μ:Measure X)
    (g:ℕ→X→ℝ) (hg:∀ i,Integrable (g i) μ)
    (hn:∀ i x,0≤g i x)
    (hB:Summable (fun i=>∫ x,g i x ∂μ)):
    ∀ᵐ x ∂μ,Summable (fun i=>g i x):=by
  have hm(i:ℕ):AEMeasurable (fun x=>ENNReal.ofReal (g i x)) μ:=
    (hg i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have he(i:ℕ):(∫⁻ x,ENNReal.ofReal (g i x) ∂μ)=ENNReal.ofReal (∫ x,g i x ∂μ):=
    (ofReal_integral_eq_lintegral_ofReal (hg i) (Eventually.of_forall (hn i))).symm
  have ht:(∑' i,∫⁻ x,ENNReal.ofReal (g i x) ∂μ)≠ ⊤:=by
    simp_rw [he]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun i=>integral_nonneg (hn i)) hB]
    exact ENNReal.ofReal_ne_top
  rw [←lintegral_tsum hm] at ht
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) ht] with x hx
  let a:ℕ → ℝ≥0:=fun i=>Real.toNNReal (g i x)
  have ha:Summable (fun i=>(a i:ℝ)):=by
    rw [←ENNReal.tsum_coe_ne_top_iff_summable_coe]
    simpa [a,ENNReal.ofReal] using hx.ne
  simpa [a,Real.coe_toNNReal,hn] using ha

/-- Same original one-step Bond, with arbitrary signed countable
source coefficients controlled in absolute L1. -/
theorem originalBondOutCountableAE944 (w:Bond n m)
    (f:ℕ → Config n → ℝ) (F:Config n → ℝ)
    (hf:∀ i,Measurable (f i)) (hi:∀ i,Integrable (f i) (linkMeasure n))
    (hB:Summable (fun i=>∫ U,|f i U| ∂linkMeasure n))
    (hF:F=ᵐ[linkMeasure n] (fun U=>∑' i,f i U)):
    w.out F=ᵐ[linkMeasure m] (fun V=>∑' i,w.out (f i) V):=by
  let g:=fun i:ℕ=>w.out (fun U=>|f i U|)
  have hg(i:ℕ):Integrable (g i) (linkMeasure m):=out_integrable w (hf i).abs (hi i).abs
  have hgn(i:ℕ)(V:Config m):0≤g i V:=by
    unfold g Bond.out
    exact integral_nonneg (fun U=>mul_nonneg (abs_nonneg _) (w.pos _ _))
  have hgb:Summable (fun i=>∫ V,g i V ∂linkMeasure m):=by
    have he(i:ℕ):(∫ V,g i V ∂linkMeasure m)=∫ U,|f i U| ∂linkMeasure n:=
      out_mass w (hf i).abs (hi i).abs
    simpa only [he] using hB
  have hV:=originalSignedAEPositiveSum944 (linkMeasure m) g hg hgn hgb
  have hEach(i:ℕ):∀ᵐ V ∂linkMeasure m,Integrable (fun U=>f i U*w.read U V) (linkMeasure n):=
    (joint_integrable w (hf i) (hi i)).prod_left_ae
  filter_upwards [hV,eventually_countable_forall.2 hEach] with V hVs hVe
  have hnorm(i:ℕ):(∫ U,‖f i U*w.read U V‖ ∂linkMeasure n)=g i V:=by
    unfold g Bond.out
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (w.pos _ _)]
  have hsum:Summable (fun i=>∫ U,‖f i U*w.read U V‖ ∂linkMeasure n):=by
    simpa only [hnorm] using hVs
  have H:=integral_tsum_of_summable_integral_norm hVe hsum
  unfold Bond.out
  rw [H]
  apply integral_congr_ae
  filter_upwards [hF] with U hU
  rw [hU,tsum_mul_right]

/-- Iterate through the actual microscopic-to-terminal Chain.
No replacement of source law or independently normalized history. -/
theorem originalChainOutCountableAE944 (z:Chain n m)
    (f:ℕ → Config n → ℝ) (F:Config n → ℝ)
    (hf:∀ i,Measurable (f i)) (hi:∀ i,Integrable (f i) (linkMeasure n))
    (hB:Summable (fun i=>∫ U,|f i U| ∂linkMeasure n))
    (hF:F=ᵐ[linkMeasure n] (fun U=>∑' i,f i U)):
    z.out F=ᵐ[linkMeasure m] (fun V=>∑' i,z.out (f i) V):=by
  induction z with
  | stay=>simpa only [Chain.out] using hF
  | step z w ih=>
    rw [Chain.out]
    have hM(i:ℕ):Measurable (z.out (f i)):=(chain_integral z (f i) (hf i) (hi i)).1
    have hI(i:ℕ):Integrable (z.out (f i)) _ :=(chain_integral z (f i) (hf i) (hi i)).2.1
    have hS:Summable (fun i=>∫ U,|z.out (f i) U| ∂linkMeasure _):=
      Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>abs_nonneg _))
        (fun i=>originalChainOutL1_944 z (f i) (hf i) (hi i)) hB
    simpa only [Chain.out] using (originalBondOutCountableAE944 w
      (fun i=>z.out (f i)) (z.out F) hM hI hS ih)

#print axioms originalSignedAEPositiveSum944
#print axioms originalBondOutCountableAE944
#print axioms originalChainOutCountableAE944
end XuGap.MagneticGrid
