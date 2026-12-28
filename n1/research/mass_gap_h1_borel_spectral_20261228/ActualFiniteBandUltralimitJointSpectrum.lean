import XuGap.ActualFiniteBandUltralimitBorelMeasure
import XuGap.ActualFiniteBandUltralimitBorelStar
import XuGap.ActualFiniteBandUltralimitBorelMul
import XuGap.ActualFiniteBandUltralimitMeasureFuture

/-! Construct the full joint spectrum on the actual rescaled ultralimit,
with genuine bounded Borel reads, positive energy, and the actual
rescaled translation group. No external spectral realization assumed. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

def actualJointSpectrum (hp : ∀ n, 0 < e n) : JointSpectrum (Hilbert U S e he) where
  μ := actualLimitMeasure U S e he
  finite := actualLimitMeasure_finite U S e he
  future := actualLimitMeasure_future U S e he
  read := actualFullRead U S e he
  one := actualFullRead_one U S e he hp
  zero := actualFullRead_zero U S e he
  scale := by
    intro c f hf
    have hb : BoundedSymbol (fun p => c*f p) := by
      obtain ⟨hm,K,hK⟩ := hf
      refine ⟨measurable_const.mul hm,‖c‖*K,fun p => ?_⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK p) (norm_nonneg _)
    rw [actualFullRead_bounded U S e he _ hb,actualFullRead_bounded U S e he _ hf]
    exact actualBorelRead_scale U S e he f hf c hb
  sub := by
    intro f g hf hg
    rw [actualFullRead_bounded U S e he _ (hf.diff hg),actualFullRead_bounded U S e he _ hf,
      actualFullRead_bounded U S e he _ hg]
    exact actualBorelRead_sub U S e he f g hf hg
  mul := by
    intro f g hf hg
    rw [actualFullRead_bounded U S e he _ (hf.product hg),actualFullRead_bounded U S e he _ hf,
      actualFullRead_bounded U S e he _ hg]
    exact actualBorelRead_mul U S e he f g hf hg
  starLaw := by
    intro f hf x y
    have hs : BoundedSymbol (fun p => star (f p)) := by
      obtain ⟨hm,C,hC⟩ := hf
      exact ⟨Complex.continuous_conj.measurable.comp hm,C,fun p => by simpa using hC p⟩
    rw [actualFullRead_bounded U S e he _ hf,actualFullRead_bounded U S e he _ hs]
    exact actualBorelRead_starLaw U S e he f hf hs x y
  cost := by
    intro f hf C hC
    rw [actualFullRead_bounded U S e he _ hf]
    exact actualBorelRead_cost U S e he f hf C hC
  measure := by
    intro f hf x
    rw [actualFullRead_bounded U S e he _ hf]
    exact actualBorelRead_measure U S e he x f hf hp
  square := by
    intro f hf x
    rw [actualFullRead_bounded U S e he _ hf]
    exact actualBorelRead_square U S e he f hf x

theorem actualJointSpectrum_continuous (hp : ∀ n, 0 < e n) (f : FourMomentum → ℂ)
    (hf : BoundedSymbol f) (hc : Continuous f) :
    (actualJointSpectrum U S e he hp).read f = readBounded U S e he f hf := by
  change actualFullRead U S e he f = _
  rw [actualFullRead_bounded U S e he _ hf]
  exact actualBorelRead_continuous U S e he f hf hc hp

theorem actualJointSpectrum_translation (hp : ∀ n, 0 < e n) (x : FourMomentum) :
    (actualJointSpectrum U S e he hp).U x = scaledTranslation U S e he x :=
  actualFullRead_character U S e he x hp


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualJointSpectrum
#print axioms XuGap.ActualUltraPreHilbert.actualJointSpectrum_continuous
#print axioms XuGap.ActualUltraPreHilbert.actualJointSpectrum_translation
end XuGap
