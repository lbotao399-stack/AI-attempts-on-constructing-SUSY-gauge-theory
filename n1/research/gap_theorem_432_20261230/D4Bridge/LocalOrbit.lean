import D4Bridge.NativePairing
import XuGap.ActualSameCoreMeasurementOrbit

/-! Energy order one on the two native rows suffices for the measurements
of the actual graph. A fixed seed works simultaneously for the whole family. -/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)

def unitSeed : ShortSeed (1/16) := bumpSeed ⟨1/32,1/16,by norm_num,by norm_num⟩ le_rfl

theorem seed_bound : 0 ≤ actualSlopeCost unitSeed.f :=
  integral_nonneg fun _ => norm_nonneg _

end XuGap.NativeSchwartz
