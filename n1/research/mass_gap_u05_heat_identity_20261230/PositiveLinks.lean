import ThermalWords.Gauge
import XuGap.ActualU2DenominatorBridge

/-! Strict positivity by full support of product Haar and the positive collar at the identity configuration. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}

theorem positive_links (β : ℝ) {f : Config n → ℂ}
    (h : Continuous f) (p : ∀ U, 0 < (f U).re) (q : ∀ U, (f U).im = 0) :
    ∃ t : ℝ, 0 < t ∧ linkRead β f = (t:ℂ) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have hhaar : Measure.IsOpenPosMeasure (gaugeHaar:Measure SU2) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ:=gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ]; norm_num)
  letI : ∀ _ : Link n, Measure.IsOpenPosMeasure gaugeHaar := fun _ => hhaar
  letI : Measure.IsOpenPosMeasure (linkMeasure n) := by
    unfold linkMeasure
    exact Measure.pi.isOpenPosMeasure _
  let v := fun U : Config n => gaugeDensity β U * (f U).re
  have hv : Continuous v := (gaugeDensity_continuous β).mul (Complex.continuous_re.comp h)
  have hi : Integrable v (linkMeasure n) :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ v := fun U => mul_nonneg (gauge_density_nonnegative β U) (p U).le
  have ht : v (identityConfig n) ≠ 0 :=
    (mul_pos (identity_gauge_positive β) (p _)).ne'
  refine ⟨_,integral_pos_of_integrable_nonneg_nonzero hv hi hn ht,?_⟩
  have e (U) : (gaugeDensity β U:ℂ) * f U = (v U:ℂ) := by
    have hs : ((f U).re:ℂ) = f U := Complex.ext rfl (q U).symm
    unfold v
    rw [Complex.ofReal_mul,hs]
  simp only [linkRead,e,integral_complex_ofReal]

#print axioms ThermalWords.positive_links

end ThermalWords
end
