import XuGap.ActualFiniteBandUltralimitBorelVector
import XuGap.ActualCompactL2Dominated

/-! The unique vector Borel limit is linear in the Hilbert vector via a
common approximation under the sum of three actual scalar measures. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

theorem actualCommonApprox_three (x y z : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) :
    ∃ g : ℕ → C_c(FourMomentum,ℂ), ∀ w : Hilbert U S e he, w = x ∨ w = y ∨ w = z →
      Tendsto (fun n => ∫ p, ‖f p-g n p‖^2 ∂actualLimitMeasure U S e he w) atTop (𝓝 0) := by
  let μ := actualLimitMeasure U S e he
  let ν := μ x+μ y+μ z
  letI := actualLimitMeasure_finite U S e he x
  letI := actualLimitMeasure_finite U S e he y
  letI := actualLimitMeasure_finite U S e he z
  have hν : IsFiniteMeasure ν := by
    change IsFiniteMeasure (actualLimitMeasure U S e he x + actualLimitMeasure U S e he y +
      actualLimitMeasure U S e he z)
    infer_instance
  letI := hν
  have h (n : ℕ) := boundedSymbol_approx_all_dominated f hf ν
    (show 0 < (1:ℝ)/(n+1) by positivity)
  choose g hg using h
  refine ⟨g,fun w hw => ?_⟩
  have hle : μ w ≤ ν := by
    rcases hw with rfl | rfl | rfl
    · exact le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)
    · exact le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl)
    · exact Measure.le_add_left le_rfl
  apply squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _) (fun n => hg n (μ w) hle)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem actualBorelVector_add (x y : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) :
    actualBorelVector U S e he (x+y) f hf =
      actualBorelVector U S e he x f hf + actualBorelVector U S e he y f hf := by
  obtain ⟨g,hg⟩ := actualCommonApprox_three U S e he x y (x+y) f hf
  have hx := actualBorelVector_unique U S e he x f hf g (hg x (Or.inl rfl))
  have hy := actualBorelVector_unique U S e he y f hf g (hg y (Or.inr (Or.inl rfl)))
  have hxy := actualBorelVector_unique U S e he (x+y) f hf g (hg (x+y) (Or.inr (Or.inr rfl)))
  exact tendsto_nhds_unique hxy (by simpa only [map_add] using hx.add hy)

theorem actualBorelVector_smul (c : ℂ) (x : Hilbert U S e he) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) :
    actualBorelVector U S e he (c • x) f hf =
      c • actualBorelVector U S e he x f hf := by
  obtain ⟨g,hg⟩ := actualCommonApprox_three U S e he x (c • x) x f hf
  have hx := actualBorelVector_unique U S e he x f hf g (hg x (Or.inl rfl))
  have hcx := actualBorelVector_unique U S e he (c • x) f hf g (hg (c • x) (Or.inr (Or.inl rfl)))
  exact tendsto_nhds_unique hcx (by simpa only [map_smul] using hx.const_smul c)


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualCommonApprox_three
#print axioms XuGap.ActualUltraPreHilbert.actualBorelVector_add
#print axioms XuGap.ActualUltraPreHilbert.actualBorelVector_smul
end XuGap
