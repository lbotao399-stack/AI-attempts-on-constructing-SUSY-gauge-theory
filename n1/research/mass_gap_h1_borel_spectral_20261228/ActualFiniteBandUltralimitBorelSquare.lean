import XuGap.ActualFiniteBandUltralimitBorelVector
import XuGap.ActualMemLpNormSquare

/-! Exact squared norm and operator bound of the actual vector Borel read. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem boundedSymbol_memLp_two (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) : MemLp f 2 (actualLimitMeasure U S e he x) := by
  letI := actualLimitMeasure_finite U S e he x
  obtain ⟨hm,C,hC⟩ := hf
  exact MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)

theorem actualBorelVector_square (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) :
    ‖actualBorelVector U S e he x f hf‖^2 = ∫ p, ‖f p‖^2 ∂actualLimitMeasure U S e he x := by
  let μ := actualLimitMeasure U S e he x
  let g (n : ℕ) := actualApprox U S e he x f hf n
  have hfm : MemLp f 2 μ := boundedSymbol_memLp_two U S e he x f hf
  have hgm (n : ℕ) : MemLp (fun p => g n p) 2 μ :=
    boundedSymbol_memLp_two U S e he x _ (ccCplxSymbol_bounded (g n))
  let G (n : ℕ) := (hgm n).toLp (fun p => g n p)
  let F := hfm.toLp f
  have hdist (n : ℕ) : ‖F-G n‖^2 ≤ (1:ℝ)/(n+1) := by
    unfold F G
    rw [← MemLp.toLp_sub,memLp_two_norm_square]
    exact actualApprox_bound U S e he x f hf n
  have hG : Tendsto G atTop (𝓝 F) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hlim.eventually (eventually_lt_nhds (show 0 < ε^2 by positivity))] with n hn
    rw [dist_eq_norm,norm_sub_rev]
    by_contra! h
    have hh := mul_self_le_mul_self hε.le h
    nlinarith [hdist n]
  have hGnorm : Tendsto (fun n => ‖G n‖^2) atTop (𝓝 (‖F‖^2)) :=
    hG.norm.pow 2
  have hvec := (actualBorelVector_tendsto U S e he x f hf).norm.pow 2
  have hsame (n : ℕ) : ‖G n‖^2 = ‖ccCplxRead U S e he (g n) x‖^2 := by
    unfold G
    rw [memLp_two_norm_square,ccCplxRead_square]
  have h := tendsto_nhds_unique (hGnorm.congr' (Eventually.of_forall hsame)) hvec
  rw [← h]
  exact memLp_two_norm_square f hfm

theorem actualBorelVector_bound (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) (K : ℝ) (hk : ∀ p, ‖f p‖ ≤ K) :
    ‖actualBorelVector U S e he x f hf‖ ≤ K*‖x‖ := by
  have hK : 0 ≤ K := (norm_nonneg (f 0)).trans (hk 0)
  have hμ := actualLimitMeasure_mass_le U S e he x
  have hfin := actualLimitMeasure_finite U S e he x
  letI := hfin
  have hsq : ‖actualBorelVector U S e he x f hf‖^2 ≤ (K*‖x‖)^2 := by
    rw [actualBorelVector_square U S e he x f hf]
    calc
      _ ≤ ∫ _ : FourMomentum, K^2 ∂actualLimitMeasure U S e he x :=
        integral_mono (boundedSymbol_integrable_sq U S e he x f hf) (integrable_const _)
          (fun p => by nlinarith [mul_self_le_mul_self (norm_nonneg (f p)) (hk p)])
      _ = (actualLimitMeasure U S e he x univ).toReal * K^2 := by
        simp [integral_const,measureReal_def,smul_eq_mul]
      _ ≤ ‖x‖^2 * K^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa [ENNReal.toReal_ofReal (sq_nonneg ‖x‖)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
      _ = _ := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hK (norm_nonneg _))


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.boundedSymbol_memLp_two
#print axioms XuGap.ActualUltraPreHilbert.actualBorelVector_square
#print axioms XuGap.ActualUltraPreHilbert.actualBorelVector_bound
end XuGap
