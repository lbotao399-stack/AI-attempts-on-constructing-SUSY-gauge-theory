import XuGap.QuartetGauge
import XuGap.DiscardMass

/-!
# Gauge-invariant continuous integrands on the actual A and P boxes
-/

noncomputable section
open Matrix Finset MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n] (b : PairBoundary)

theorem PairBoundary.two_site_gauge (x y : BoxSite n) (l : BoxSite n → GaugeSU)
    (U : BoxGauge n) :
    twoSiteMark (b.dirac (gaugeChange l U)) x y = twoSiteMark (b.dirac U) x y := by
  cases b
  · have hd (V : BoxGauge n) : (physicalOverlap V)ᵀ * chargeForm n =
        chargeForm n * physicalOverlap V := by
      simpa only [massiveOverlap_zero] using massiveOverlap_charge V 0
    apply (twoSiteMark_gauge x y l (hd U) (hd _) ?_).symm
    simpa only [majoranaMatrix, massiveOverlap_zero] using majoranaMatrix_gauge l U 0
  · exact (twoSiteMark_gauge x y l (magneticOverlap_charge U) (magneticOverlap_charge _)
      (magneticMajorana_gauge l U)).symm

theorem PairBoundary.four_gauge (l : BoxSite n → GaugeSU) (U : BoxGauge n) :
    fourDensity (b.dirac (gaugeChange l U)) = fourDensity (b.dirac U) := by
  simp only [fourDensity,b.two_site_gauge]

theorem PairBoundary.discard_gauge {I : Type} [Fintype I] [Nonempty I]
    (f : I → BoxSite n → ℝ) (bad : I → Finset I)
    (l : BoxSite n → GaugeSU) (U : BoxGauge n) :
    discardMax f bad (b.dirac (gaugeChange l U)) = discardMax f bad (b.dirac U) := by
  simp only [discardMax,discardWeight,b.two_site_gauge]

def PairBoundary.weighted (β : ℝ) (F : CBlock (FullSlot n) → ℝ) (U : BoxGauge n) : ℝ :=
  b.faceProduct β U * F (b.dirac U)

def PairBoundary.linkIntegral (β : ℝ) (F : CBlock (FullSlot n) → ℝ) : ℝ :=
  ∫ U, b.weighted β F U ∂boxHaar n

theorem PairBoundary.weighted_continuous (β : ℝ)
    {F : CBlock (FullSlot n) → ℝ} (hf : Continuous F) :
    Continuous (b.weighted β F) := by
  cases b
  · exact (gaugeDensity_continuous β).mul (hf.comp physicalOverlap_continuous)
  · exact (magneticDensity_continuous β).mul (hf.comp magneticOverlap_continuous)

theorem PairBoundary.weighted_integrable (β : ℝ)
    {F : CBlock (FullSlot n) → ℝ} (hf : Continuous F) :
    Integrable (b.weighted β F) (boxHaar n) :=
  (b.weighted_continuous β hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem PairBoundary.link_nonneg (β : ℝ) {F : CBlock (FullSlot n) → ℝ}
    (hf : ∀ D, chargedOverlap D → 0 ≤ F D) : 0 ≤ b.linkIntegral β F := by
  apply integral_nonneg
  intro U
  by_cases hu : b.faceProduct β U = 0
  · simp only [weighted, hu,zero_mul,Pi.zero_apply,le_refl]
  exact mul_nonneg (b.gauge_nonneg β U) (hf _ (b.charged hu))

theorem PairBoundary.link_mono (β : ℝ) {F G : CBlock (FullSlot n) → ℝ}
    (hf : Continuous F) (hg : Continuous G)
    (h : ∀ D, chargedOverlap D → F D ≤ G D) :
    b.linkIntegral β F ≤ b.linkIntegral β G := by
  apply integral_mono (b.weighted_integrable β hf) (b.weighted_integrable β hg)
  intro U
  by_cases hu : b.faceProduct β U = 0
  · simp only [weighted,hu,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (h _ (b.charged hu)) (b.gauge_nonneg β U)

end XuGap

#print axioms XuGap.PairBoundary.two_site_gauge
#print axioms XuGap.PairBoundary.four_gauge
#print axioms XuGap.PairBoundary.discard_gauge
#print axioms XuGap.PairBoundary.weighted_continuous
#print axioms XuGap.PairBoundary.weighted_integrable
#print axioms XuGap.PairBoundary.link_nonneg
#print axioms XuGap.PairBoundary.link_mono
