import SeaSpectator.Dual

/-! Exact scalar error formula. For contractions, loss vanishes precisely at the matching phase of every nonzero atom. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra

def loss (q z : ℂ) : ℝ := ‖z‖ * (‖q - phase z‖^2 + (1 - ‖q‖^2))

theorem reverse_phase (z : ℂ) : (‖z‖:ℂ) * conj (phase z) = z := by
  calc
    _ = phase z * z * conj (phase z) := by rw [phase_read]
    _ = z * (phase z * conj (phase z)) := by ring
    _ = z := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm]; norm_num

theorem loss_eq (q z : ℂ) : loss q z = 2 * (‖z‖ - (q*z).re) := by
  have he : (q*z).re = ‖z‖ * (q * conj (phase z)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [mul_left_comm,reverse_phase]
  unfold loss
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,phase_norm,he]
  ring

theorem loss_lower {q : ℂ} (hq : ‖q‖ ≤ 1) (z : ℂ) :
    ‖z‖ * ‖q - phase z‖^2 ≤ loss q z := by
  unfold loss
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by nlinarith [norm_nonneg q])) (norm_nonneg z)

theorem loss_nonneg {q : ℂ} (hq : ‖q‖ ≤ 1) (z : ℂ) : 0 ≤ loss q z :=
  (mul_nonneg (norm_nonneg _) (sq_nonneg _)).trans (loss_lower hq z)

theorem loss_zero {q z : ℂ} (hq : ‖q‖ ≤ 1) (hz : z ≠ 0) :
    loss q z = 0 ↔ q = phase z := by
  constructor
  · intro h
    have he := (loss_lower hq z).trans h.le
    have h0 : ‖q - phase z‖^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right he (norm_pos_iff.mpr hz)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  · rintro rfl
    simp [loss,phase_norm]

#print axioms XuGap.SeaSpectator.loss
#print axioms XuGap.SeaSpectator.reverse_phase
#print axioms XuGap.SeaSpectator.loss_eq
#print axioms XuGap.SeaSpectator.loss_lower
#print axioms XuGap.SeaSpectator.loss_nonneg
#print axioms XuGap.SeaSpectator.loss_zero

end XuGap.SeaSpectator
