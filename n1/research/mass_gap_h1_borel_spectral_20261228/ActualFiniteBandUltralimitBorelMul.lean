import XuGap.ActualFiniteBandUltralimitBorelRead
import XuGap.ActualCompactL2Uniform

/-! Multiplication of actual bounded Borel operators. The first sequence
is uniformly bounded and approximates under both actual source measures;
the second is taken in the original state. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem actualUniformApprox_two (x y : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) (K : ℝ) (hK : 0 < K) (hk : ∀ p, ‖f p‖ ≤ K) :
    ∃ g : ℕ → C_c(FourMomentum,ℂ), (∀ n p, ‖g n p‖ ≤ K) ∧
      ∀ w : Hilbert U S e he, w = x ∨ w = y →
      Tendsto (fun n => ∫ p, ‖f p-g n p‖^2 ∂actualLimitMeasure U S e he w) atTop (𝓝 0) := by
  let μ := actualLimitMeasure U S e he
  let ν := μ x+μ y
  letI := actualLimitMeasure_finite U S e he x
  letI := actualLimitMeasure_finite U S e he y
  have hν : IsFiniteMeasure ν := by
    change IsFiniteMeasure (actualLimitMeasure U S e he x + actualLimitMeasure U S e he y)
    infer_instance
  letI := hν
  have h (n : ℕ) := boundedSymbol_uniformApprox_all_dominated f hf K hK hk ν
    (show 0 < (1:ℝ)/(n+1) by positivity)
  choose g hgb hg using h
  refine ⟨g,hgb,fun w hw => ?_⟩
  have hle : μ w ≤ ν := by
    rcases hw with rfl | rfl
    · exact Measure.le_add_right le_rfl
    · exact Measure.le_add_left le_rfl
  apply squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _) (fun n => hg n (μ w) hle)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem ccCplxRead_product (g h : C_c(FourMomentum,ℂ)) :
    ccCplxRead U S e he (g*h) = ccCplxRead U S e he g * ccCplxRead U S e he h := by
  unfold ccCplxRead
  have hEq : ccCplxSymbol (g*h) = fun p => ccCplxSymbol g p*ccCplxSymbol h p := by
    funext p
    rfl
  rw [readBounded_congr U S e he (ccCplxSymbol_bounded _) ((ccCplxSymbol_bounded g).product (ccCplxSymbol_bounded h)) hEq]
  exact readBounded_product U S e he (ccCplxSymbol_bounded g) (ccCplxSymbol_bounded h)

theorem actualBorelRead_mul (f g : FourMomentum → ℂ) (hf : BoundedSymbol f) (hg : BoundedSymbol g) :
    actualBorelRead U S e he (fun p => f p*g p) (hf.product hg) =
      actualBorelRead U S e he f hf * actualBorelRead U S e he g hg := by
  apply ContinuousLinearMap.ext
  intro x
  let μ := actualLimitMeasure U S e he x
  let y := actualBorelRead U S e he g hg x
  obtain ⟨K,hK⟩ := hf.2
  obtain ⟨D,hD⟩ := hg.2
  have hK0 : 0 ≤ K := (norm_nonneg (f 0)).trans (hK 0)
  have hD0 : 0 ≤ D := (norm_nonneg (g 0)).trans (hD 0)
  let C := K+1
  have hC : 0 < C := by dsimp [C]; linarith
  obtain ⟨F,hFb,hF⟩ := actualUniformApprox_two U S e he x y f hf C hC
    (fun p => (hK p).trans (by dsimp [C]; linarith))
  let G := actualApprox U S e he x g hg
  have hG : Tendsto (fun n => ∫ p, ‖g p-G n p‖^2 ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _)
      (actualApprox_bound U S e he x g hg) tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => ∫ p, ‖f p*g p-(F n*G n) p‖^2 ∂μ) atTop (𝓝 0) := by
    have hlim := ((hF x (Or.inl rfl)).const_mul (2*D^2)).add (hG.const_mul (2*C^2))
    simp only [mul_zero,add_zero] at hlim
    apply squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _) _ hlim
    intro n
    have hfi := boundedSymbol_integrable_sq U S e he x _ (hf.diff (ccCplxSymbol_bounded (F n)))
    have hgi := boundedSymbol_integrable_sq U S e he x _ (hg.diff (ccCplxSymbol_bounded (G n)))
    have hfg := boundedSymbol_integrable_sq U S e he x _ ((hf.product hg).diff (ccCplxSymbol_bounded (F n*G n)))
    change Integrable (fun p => ‖f p-F n p‖^2) μ at hfi
    change Integrable (fun p => ‖g p-G n p‖^2) μ at hgi
    change Integrable (fun p => ‖f p*g p-(F n*G n) p‖^2) μ at hfg
    change (∫ p, ‖f p*g p-(F n*G n) p‖^2 ∂μ) ≤
      2*D^2*(∫ p, ‖f p-F n p‖^2 ∂μ)+2*C^2*(∫ p, ‖g p-G n p‖^2 ∂μ)
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hfi.const_mul _) (hgi.const_mul _)]
    apply integral_mono hfg ((hfi.const_mul _).add (hgi.const_mul _))
    intro p
    change ‖f p*g p-(F n p*G n p)‖^2 ≤ 2*D^2*‖f p-F n p‖^2+2*C^2*‖g p-G n p‖^2
    have hEq : f p*g p-F n p*G n p = (f p-F n p)*g p+F n p*(g p-G n p) := by ring
    rw [hEq]
    have htri := norm_add_le ((f p-F n p)*g p) (F n p*(g p-G n p))
    rw [norm_mul,norm_mul] at htri
    have htri' := htri.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hD p) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hFb n p) (norm_nonneg _)))
    nlinarith [mul_self_le_mul_self (norm_nonneg _) htri',
      sq_nonneg (‖f p-F n p‖*D-C*‖g p-G n p‖)]
  have h := actualBorelVector_unique U S e he x (fun p => f p*g p) (hf.product hg)
    (fun n => F n*G n) ht
  have hy := actualBorelVector_unique U S e he y f hf F (hF y (Or.inr rfl))
  have hGlim := actualBorelVector_tendsto U S e he x g hg
  let A (n : ℕ) := ccCplxRead U S e he (F n)
  let v (n : ℕ) := ccCplxRead U S e he (G n) x
  have hv : Tendsto v atTop (𝓝 y) := hGlim
  have hAA (n : ℕ) : ‖A n‖ ≤ C := by
    change ‖ccCplxRead U S e he (F n)‖ ≤ C
    rw [← actualBorelRead_compact U S e he (F n)]
    exact actualBorelRead_cost U S e he _ _ C (hFb n)
  have hzero : Tendsto (fun n => A n (v n-y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim := (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul C
    simp only [mul_zero] at hlim
    apply squeeze_zero (fun n => norm_nonneg _) _ hlim
    exact fun n => (A n).le_of_opNorm_le (hAA n) _
  have hprod := hzero.add hy
  rw [zero_add] at hprod
  have hprod' : Tendsto (fun n => A n (v n)) atTop (𝓝 (actualBorelVector U S e he y f hf)) := by
    apply hprod.congr'
    filter_upwards with n
    change A n (v n-y)+A n y = A n (v n)
    simp [map_sub]
  have hprod'' : Tendsto (fun n => ccCplxRead U S e he (F n*G n) x) atTop
      (𝓝 (actualBorelVector U S e he y f hf)) := by
    apply hprod'.congr'
    filter_upwards with n
    rw [ccCplxRead_product,ContinuousLinearMap.mul_apply]
  exact tendsto_nhds_unique h hprod''


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualUniformApprox_two
#print axioms XuGap.ActualUltraPreHilbert.ccCplxRead_product
#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_mul
end XuGap
