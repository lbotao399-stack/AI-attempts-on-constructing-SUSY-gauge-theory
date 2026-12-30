import SeaEndpoint.Color

/-! A finite rotation argument fixes the normalized second moment without any distributional input. -/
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
variable (a b : Fin 3)

theorem same_channel (F : ℝ → ℝ) :
    (∫ u, F (channel a b u) ∂gaugeHaar) = ∫ u, F (channel a 0 u) ∂gaugeHaar := by
  apply rotate_three (fun k => ∫ u, F (channel a k u) ∂gaugeHaar) _ b
  intro k
  dsimp only
  rw [← right_law rotor⁻¹ (fun u => F (channel a k u))]
  simp only [channel,rotate_entry]

theorem cont_int {E : Type*} [NormedAddCommGroup E] {F : SU2 → E}
    (h : Continuous F) : Integrable F gaugeHaar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem second_channel :
    (∫ u, channel a b u ^ 2 ∂gaugeHaar) = 1 / 3 := by
  have e : (∫ u, ∑ k : Fin 3, channel a k u ^ 2 ∂gaugeHaar) = 1 := by
    simp [channel_sum]
  rw [integral_finset_sum Finset.univ (fun k _ => cont_int ((channel_cont a k).pow 2))] at e
  simp only [show ∀ k, (∫ u, channel a k u ^ 2 ∂gaugeHaar) =
      ∫ u, channel a 0 u ^ 2 ∂gaugeHaar from fun k => same_channel a k (· ^ 2)] at e
  rw [show (∫ u, channel a b u ^ 2 ∂gaugeHaar) =
      ∫ u, channel a 0 u ^ 2 ∂gaugeHaar from same_channel a b (· ^ 2)]
  norm_num at e
  linarith

#print axioms XuGap.SeaEndpoint.same_channel
#print axioms XuGap.SeaEndpoint.cont_int
#print axioms XuGap.SeaEndpoint.second_channel

end XuGap.SeaEndpoint
