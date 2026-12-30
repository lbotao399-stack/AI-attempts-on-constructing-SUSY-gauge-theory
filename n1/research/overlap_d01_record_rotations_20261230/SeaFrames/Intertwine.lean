import SeaRecords.Result
import SeaRoots.Cross

/-! A change of frame respects every full height, including a degenerate or zero height. No matching of eigenbases is needed. -/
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

theorem turn_energy :
    turn g (inverseEnergy U) = inverseEnergy (gauge g U) := by
  rw [inverseEnergy, map_mul, turn_star, turn_overlap]
  rfl

theorem right_height (c : ℝ) :
    turn g (heightProjection U c) * inverseEnergy (gauge g U) =
      ((c^2 : ℝ) : ℂ) • turn g (heightProjection U c) := by
  have comm := height_commutes (U := U) (Commute.refl (inverseEnergy U)) c
  rw [← turn_energy, ← map_mul, comm.eq, height_energy, map_smul]

theorem separated {c d : ℝ} (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows (gauge g U))
    (hne : c ≠ d) :
    turn g (heightProjection U c) * heightProjection (gauge g U) d = 0 := by
  have he : ((c^2 : ℝ) : ℂ) ≠ ((d^2 : ℝ) : ℂ) := by
    intro e
    exact hne (by simpa only [Real.sqrt_sq (height_nonneg hc), Real.sqrt_sq (height_nonneg hd)]
      using congrArg Real.sqrt (Complex.ofReal_injective e))
  have e := mul_assoc (turn g (heightProjection U c)) (inverseEnergy (gauge g U))
    (heightProjection (gauge g U) d)
  rw [right_height, height_energy, smul_mul_assoc, mul_smul_comm] at e
  exact (smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr e :
    (((c^2 : ℝ) : ℂ) - ((d^2 : ℝ) : ℂ)) •
      (turn g (heightProjection U c) * heightProjection (gauge g U) d) = 0)).resolve_left
      (sub_ne_zero.mpr he)

#print axioms XuGap.SeaFrames.turn_energy
#print axioms XuGap.SeaFrames.right_height
#print axioms XuGap.SeaFrames.separated

end XuGap.SeaFrames
