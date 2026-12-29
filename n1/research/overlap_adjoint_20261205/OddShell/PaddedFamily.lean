import OddShell.PaddedRead
import XuGap.ActualOriginalTimeFamilyFromRaw

/-! All orders on the original time-read family, with the same constant for every window pair. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

open ActualUltraPreHilbert
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (X : ContinuumSector S L ι)

theorem padded_read_family {a : ℝ} (i : ι)
    (h : Tendsto (fun E : ℝ => ‖physicalPoint (X.fields.form i) E 0‖ / E^a)
      (𝓝[>] 0) (𝓝 0))
    (e : ℕ → ℝ) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
    (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (r : ℕ) :
    ActualRawLinearShell S U e
      (actualOriginalTimeReadFamily X e i f (fun n => ↑((e n)^(-a))) r) := by
  refine ⟨1,zero_le_one,fun j k => ?_⟩
  exact (padded_read_small X i h e hp he _ (actualTimeDiffIter_compact f hf r) j k
    (δ := 1 * (1+(j:ℝ)+k) / (1+|(j:ℝ)-k|)^3) (by positivity)).filter_mono hu

#print axioms XuGap.NativeSchwartz.padded_read_family
end XuGap.NativeSchwartz
