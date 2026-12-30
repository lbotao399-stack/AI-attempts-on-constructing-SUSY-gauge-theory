import SeaFrames.Intertwine

/-! Covariance for arbitrary complex spectral weights by an exact double resolution. The two finite spectra need no common indexing. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {n : ℕ} [NeZero n] (g : Frames n) (U : Config n)

def filterOp (q : ℝ → ℂ) : Op n :=
  ∑ c ∈ spectrumRows U, q c • heightProjection U c

theorem turn_filter (q : ℝ → ℂ) :
    turn g (filterOp U q) = filterOp (gauge g U) q := by
  have hu : ∑ c ∈ spectrumRows U, turn g (heightProjection U c) = 1 := by
    rw [← map_sum, spectral_partition, turn_one]
  conv_lhs =>
    rw [← mul_one (turn g (filterOp U q)), ← spectral_partition (gauge g U)]
  conv_rhs =>
    rw [← one_mul (filterOp (gauge g U) q), ← hu]
  unfold filterOp
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_smul, smul_mul_assoc, mul_smul_comm]
  by_cases e : c = d
  · rw [e]
  · rw [separated g U hc hd e, smul_zero, smul_zero]

theorem point_filter (c : ℝ) (hc : c ∈ spectrumRows U) :
    filterOp U (fun d => if d = c then 1 else 0) = heightProjection U c := by
  simp [filterOp, ite_smul, hc]

theorem common_height {c : ℝ} (hc : c ∈ spectrumRows U)
    (hc' : c ∈ spectrumRows (gauge g U)) :
    turn g (heightProjection U c) = heightProjection (gauge g U) c := by
  rw [← point_filter U c hc, turn_filter, point_filter _ c hc']

#print axioms XuGap.SeaFrames.filterOp
#print axioms XuGap.SeaFrames.turn_filter
#print axioms XuGap.SeaFrames.point_filter
#print axioms XuGap.SeaFrames.common_height

end XuGap.SeaFrames
