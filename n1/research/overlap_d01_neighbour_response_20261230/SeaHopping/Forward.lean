import SeaHopping.Response

/-! Resolve the graded commutator into its forward and backward parts using the exact twisted shifts. Keep their relative minus sign. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

def forward (U : Config n) (μ : Fin 4) : Op n := liftSpin (gammaSpin μ) * shift U μ

theorem hop_forward (U : Config n) (μ : Fin 4) :
    hop U μ = forward U μ - star (forward U μ) := by
  rw [hop,forward,star_mul,liftSpin_star,gamma_star,mul_sub]
  exact congrArg (_ - ·) ((actualWilsonFrame U).spin_star μ μ).eq

theorem flip_forward (U : Config n) (μ : Fin 4) :
    chir * forward U μ * chir = -forward U μ := by
  let W := actualWilsonFrame U
  change W.chir * (W.gamma μ * W.T μ) * W.chir = -(W.gamma μ * W.T μ)
  rw [← mul_assoc,W.graded,neg_mul,neg_mul,mul_assoc (W.gamma μ) W.chir,(W.signs μ).eq,
    ← mul_assoc (W.gamma μ),mul_assoc,W.chirSq,mul_one]

theorem forward_turn (U : Config n) (μ : Fin 4) (g : Frames n) :
    turn g (forward U μ) = forward (gauge g U) μ := by
  rw [forward,map_mul,turn_spin,turn_shift]
  rfl

include h in
theorem trace_back (μ : Fin 4) :
    Matrix.trace (star (forward U μ) * center U m) =
      -star (Matrix.trace (forward U μ * center U m)) := by
  have e : chir * star (forward U μ) * chir = -star (forward U μ) := by
    have t := congrArg star (flip_forward U μ)
    simpa only [star_mul,star_neg,actual_chir_star,mul_assoc] using t
  rw [← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,center_chir h]
  rw [mul_assoc chir (center U m),mul_assoc,Matrix.trace_mul_comm chir,
    mul_assoc (center U m),mul_assoc (center U m),
    e,mul_neg,Matrix.trace_neg,neg_neg,Matrix.trace_mul_comm]

#print axioms XuGap.SeaHopping.forward
#print axioms XuGap.SeaHopping.hop_forward
#print axioms XuGap.SeaHopping.flip_forward
#print axioms XuGap.SeaHopping.forward_turn
#print axioms XuGap.SeaHopping.trace_back

end XuGap.SeaHopping
