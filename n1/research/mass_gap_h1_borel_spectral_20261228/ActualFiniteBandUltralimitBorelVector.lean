import XuGap.ActualFiniteBandUltralimitCompactMetric
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! The actual vector Borel read is uniquely defined by compact continuous
L² approximation for each vector, not the discontinuous componentwise
ultralimit symbol. Linearity in the vector is proved separately via common
approximations under a finite sum of measures. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem actualApprox_exists (x : Hilbert U S e he) (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (n : ℕ) : ∃ g : C_c(FourMomentum,ℂ),
      (∫ p, ‖f p-g p‖^2 ∂actualLimitMeasure U S e he x) ≤ (1:ℝ)/(n+1) := by
  letI := actualLimitMeasure_finite U S e he x
  obtain ⟨hm,C,hC⟩ := hf
  have hmem : MemLp f (ENNReal.ofReal 2) (actualLimitMeasure U S e he x) :=
    MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  obtain ⟨g,hcompact,herr,hcont,_⟩ :=
    hmem.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0:ℝ) < 2)
      (show 0 < (1:ℝ)/(n+1) by positivity)
  exact ⟨⟨⟨g,hcont⟩,hcompact⟩, by simpa [Real.rpow_natCast] using herr⟩

def actualApprox (x : Hilbert U S e he) (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (n : ℕ) : C_c(FourMomentum,ℂ) :=
  Classical.choose (actualApprox_exists U S e he x f hf n)

theorem actualApprox_bound (x : Hilbert U S e he) (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (n : ℕ) : (∫ p, ‖f p-actualApprox U S e he x f hf n p‖^2 ∂actualLimitMeasure U S e he x)
      ≤ (1:ℝ)/(n+1) :=
  Classical.choose_spec (actualApprox_exists U S e he x f hf n)

theorem boundedSymbol_integrable_sq (x : Hilbert U S e he)
    (f : FourMomentum → ℂ) (hf : BoundedSymbol f) :
    Integrable (fun p => ‖f p‖^2) (actualLimitMeasure U S e he x) := by
  letI := actualLimitMeasure_finite U S e he x
  obtain ⟨hm,C,hC⟩ := hf
  have hmem : MemLp f 2 (actualLimitMeasure U S e he x) :=
    MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hmem

theorem actualCompact_error_distance (x : Hilbert U S e he)
    (f : FourMomentum → ℂ) (hf : BoundedSymbol f) (g h : C_c(FourMomentum,ℂ)) :
    ‖ccCplxRead U S e he g x-ccCplxRead U S e he h x‖^2 ≤
      2*((∫ p, ‖f p-g p‖^2 ∂actualLimitMeasure U S e he x)+
      (∫ p, ‖f p-h p‖^2 ∂actualLimitMeasure U S e he x)) := by
  rw [ccCplxRead_dist_square U S e he]
  let μ := actualLimitMeasure U S e he x
  have hg := boundedSymbol_integrable_sq U S e he x _ (hf.diff (ccCplxSymbol_bounded g))
  have hh := boundedSymbol_integrable_sq U S e he x _ (hf.diff (ccCplxSymbol_bounded h))
  have hgh := boundedSymbol_integrable_sq U S e he x _
    ((ccCplxSymbol_bounded g).diff (ccCplxSymbol_bounded h))
  change Integrable (fun p => ‖f p-g p‖^2) μ at hg
  change Integrable (fun p => ‖f p-h p‖^2) μ at hh
  change Integrable (fun p => ‖g p-h p‖^2) μ at hgh
  rw [← integral_add hg hh,← integral_const_mul]
  apply integral_mono hgh ((hg.add hh).const_mul 2)
  intro p
  have ht : ‖g p-h p‖ ≤ ‖f p-g p‖ + ‖f p-h p‖ := by
    calc
      _ = ‖(g p-f p)+(f p-h p)‖ := by congr 1; ring
      _ ≤ ‖g p-f p‖+‖f p-h p‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev (g p) (f p)]
  have hs := mul_self_le_mul_self (norm_nonneg (g p-h p)) ht
  change ‖g p-h p‖^2 ≤ 2*(‖f p-g p‖^2+‖f p-h p‖^2)
  nlinarith [sq_nonneg (‖f p-g p‖-‖f p-h p‖)]

theorem actualApprox_cauchy (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) :
    CauchySeq (fun n => ccCplxRead U S e he (actualApprox U S e he x f hf n) x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heps : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < ε^2/8 :=
    hlim.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 heps
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hdist := actualCompact_error_distance U S e he x f hf
    (actualApprox U S e he x f hf m) (actualApprox U S e he x f hf n)
  have hm' := (actualApprox_bound U S e he x f hf m).trans_lt (hN m hm)
  have hn' := (actualApprox_bound U S e he x f hf n).trans_lt (hN n hn)
  apply lt_of_not_ge
  intro h
  have hsq := mul_self_le_mul_self hε.le h
  nlinarith

def actualBorelVector (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) : Hilbert U S e he :=
  limUnder atTop (fun n => ccCplxRead U S e he (actualApprox U S e he x f hf n) x)

theorem actualBorelVector_tendsto (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) :
    Tendsto (fun n => ccCplxRead U S e he (actualApprox U S e he x f hf n) x) atTop
      (𝓝 (actualBorelVector U S e he x f hf)) := by
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (actualApprox_cauchy U S e he x f hf)
  rw [actualBorelVector,hv.limUnder_eq]
  exact hv

theorem actualBorelVector_unique (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) (g : ℕ → C_c(FourMomentum,ℂ))
    (hg : Tendsto (fun n => ∫ p, ‖f p-g n p‖^2 ∂actualLimitMeasure U S e he x) atTop (𝓝 0)) :
    Tendsto (fun n => ccCplxRead U S e he (g n) x) atTop
      (𝓝 (actualBorelVector U S e he x f hf)) := by
  let v (n : ℕ) := ccCplxRead U S e he (actualApprox U S e he x f hf n) x
  have hv := actualBorelVector_tendsto U S e he x f hf
  have hdist : Tendsto (fun n => ‖ccCplxRead U S e he (g n) x-v n‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have heps : 0 < ε^2/8 := by positivity
    have hg' := hg.eventually (eventually_lt_nhds heps)
    have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ha' := hlim.eventually (eventually_lt_nhds heps)
    filter_upwards [hg',ha'] with n hgn han
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    have hd := actualCompact_error_distance U S e he x f hf (g n)
      (actualApprox U S e he x f hf n)
    have hab := (actualApprox_bound U S e he x f hf n).trans_lt han
    change ‖ccCplxRead U S e he (g n) x-v n‖^2 ≤ _ at hd
    by_contra! h
    have hsq := mul_self_le_mul_self hε.le h
    nlinarith
  have hzero : Tendsto (fun n => ccCplxRead U S e he (g n) x-v n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hdist
  have hsum := hzero.add hv
  simpa only [v,sub_add_cancel,zero_add] using hsum


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualApprox_exists
#print axioms XuGap.ActualUltraPreHilbert.actualApprox_bound
#print axioms XuGap.ActualUltraPreHilbert.boundedSymbol_integrable_sq
#print axioms XuGap.ActualUltraPreHilbert.actualCompact_error_distance
#print axioms XuGap.ActualUltraPreHilbert.actualApprox_cauchy
#print axioms XuGap.ActualUltraPreHilbert.actualBorelVector_tendsto
#print axioms XuGap.ActualUltraPreHilbert.actualBorelVector_unique
end XuGap
