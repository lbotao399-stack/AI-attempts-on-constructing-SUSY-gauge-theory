import D4Bridge.DyadicLimit
import XuGap.OperatorLocality
import XuGap.ShortSeed

/-! Select a cofinal ultrafilter on each dyadic subsequence.
The measurement conditions use the actual charges of that limit. -/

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

theorem dyadic_zero (u : ℕ → ℕ) (hu : StrictMono u) :
    Tendsto (dyadicEnergy ∘ u) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp hu.tendsto_atTop

variable {κ : Type*} [Fintype κ] [Nonempty κ]

end XuGap.NativeSchwartz
