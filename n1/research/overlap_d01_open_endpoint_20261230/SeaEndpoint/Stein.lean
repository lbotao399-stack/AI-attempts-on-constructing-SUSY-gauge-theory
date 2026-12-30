import SeaEndpoint.Tangent

/-! The two tangent directions imply the one-dimensional integration by parts formula for a uniform coordinate, without assuming a distribution for the transporter. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable (a : Fin 3)
variable {h d : ℝ → ℝ}

theorem diff_last (hd : ∀ x, HasDerivAt h (d x) x) (dc : Continuous d) :
    (∫ u, diffTerm h d (channel a 0 u) (channel a 2 u) ∂gaugeHaar) = 0 := by
  have e := diff_second a hd dc
  rw [← right_law rotor⁻¹,← right_law rotor⁻¹] at e
  simp only [channel,rotate_entry] at e
  exact e

def stein (h d : ℝ → ℝ) (x : ℝ) := 2*x * h x - (1-x^2) * d x

theorem stein_row (h d : ℝ → ℝ) (u : SU2) :
    stein h d (channel a 0 u) =
      diffTerm h d (channel a 0 u) (channel a 1 u) +
      diffTerm h d (channel a 0 u) (channel a 2 u) := by
  have e := channel_sum a u
  rw [Fin.sum_univ_three] at e
  unfold stein diffTerm
  linear_combination d (channel a 0 u) * e

theorem by_parts (b : Fin 3) (hd : ∀ x, HasDerivAt h (d x) x) (dc : Continuous d) :
    (∫ u, stein h d (channel a b u) ∂gaugeHaar) = 0 := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  rw [same_channel a b (stein h d)]
  simp_rw [stein_row]
  rw [integral_add (cont_int (diff_cont a hc dc 0 1)) (cont_int (diff_cont a hc dc 0 2)),
    diff_first a hd dc,diff_last a hd dc,add_zero]

#print axioms XuGap.SeaEndpoint.diff_last
#print axioms XuGap.SeaEndpoint.stein
#print axioms XuGap.SeaEndpoint.stein_row
#print axioms XuGap.SeaEndpoint.by_parts

end XuGap.SeaEndpoint
