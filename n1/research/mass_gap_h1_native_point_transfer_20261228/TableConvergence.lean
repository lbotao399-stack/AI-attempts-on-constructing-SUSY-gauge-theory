import D4Bridge.InputTable
import XuGap.LowMatrix
import XuGap.FiniteLow

/-! Each finite output truncation is a finite double sum. Uniform control
of the discarded rows yields operator norm convergence on every fixed
finite input band, without any separability condition. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H}
    {F G : CoreField S.resolution.smooth}
    {e : GapScale} {m k : ℕ} {C K : ℝ} {D : ℝ → H →L[ℂ] H} {U : ℕ → ℝ → H →L[ℂ] H}

theorem tableRight_row (S : JointSpectrum H) (e : GapScale) (h : SliceGrowth D m C)
    (f : TimeTest) (n j : ℕ) :
    (S.rescale e).resolution.band j * tableRight S e h f n =
      ∑ a ∈ Finset.range n, lowMatrix S e D f j a * (S.rescale e).resolution.band a := by
  apply ContinuousLinearMap.ext
  intro v
  let T := (polynomialOrbit (S:=S) e h).field
  change (S.rescaledPieces e).piece j (T.smear f ((S.sliceIn e n).includeBand v)) = _
  rw [T.finite_right,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  have he : (S.rescaledPieces e).piece a ((S.sliceIn e n).includeBand v) =
      (S.rescale e).resolution.band a v :=
    ((S.rescale e).resolution.band_slice n a v).trans (if_pos (Finset.mem_range.mp ha))
  rw [he]
  rfl

theorem tableRight_limit (S : JointSpectrum H) (e : GapScale) (h : SliceGrowth D m C)
    (a : ∀ i, SliceGrowth (U i) k K) (u : MatrixLimit U D atTop)
    (f : TimeTest) (n : ℕ) :
    Tendsto (fun i => tableRight S e (a i) f n) atTop (𝓝 (tableRight S e h f n)) := by
  apply output_limit (tableRight_tight S e (a 0).nonneg a f n)
    (tableRight_tight S e (Y:=fun _ : Unit => D) h.nonneg (fun _ => h) f n)
  intro j hj
  simp_rw [(S.rescale e).intervals j hj,UnitResolution.slice,Finset.sum_mul,tableRight_row]
  exact tendsto_finset_sum _ fun l _ =>
    tendsto_finset_sum _ fun i _ => (u.low S e f l i).mul_const _

#print axioms XuGap.NativeSchwartz.tableRight_row
#print axioms XuGap.NativeSchwartz.tableRight_limit
end XuGap.NativeSchwartz
