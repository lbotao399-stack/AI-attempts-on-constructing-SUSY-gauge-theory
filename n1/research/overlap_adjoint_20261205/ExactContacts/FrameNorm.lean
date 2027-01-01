import ExactContacts.FramePath

/-!
# Volume-independent Wilson bounds from the four original shifts
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame)
variable (W : WilsonFrame (Slot n))
variable [NeZero n]

theorem frame_chir : ‖W.chir‖ = 1 :=
  XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (by rw [W.chirSA,W.chirSq])

theorem addend_norm (μ : Fin 4) : ‖W.inc μ‖ ≤ 3 := by
  have w : ‖star (W.T μ)‖ = 1 := by rw [norm_star,W.shift_norm]
  have f : ‖W.diff μ‖ ≤ 1 := by
    rw [WilsonFrame.diff,norm_smul]
    exact (mul_le_mul_of_nonneg_left
      (norm_sub_le_of_le (W.shift_norm μ).le w.le) (norm_nonneg _)).trans_eq
      (WilsonFrame.half_step _)
  exact (norm_add_le_of_le (W.lap_norm μ)
    (norm_mul_le_of_le (W.gamma_norm μ).le f)).trans (by norm_num)

theorem center_norm : ‖W.H‖ ≤ 13 := by
  have w := norm_sum_le_of_le Finset.univ (f:=W.inc) (n:=fun _ => (3:ℝ))
    (fun μ _ => addend_norm W μ)
  have e : ‖-(1:Op n)‖ ≤ 1 := by rw [norm_neg,norm_one]
  exact (norm_mul_le_of_le (frame_chir W).le (norm_add_le_of_le e w)).trans (by norm_num)

theorem addend_change (μ : Fin 4) {F R : Op n}
    (a : ‖F - W.T μ‖ ≤ δ) (b : ‖R - star (W.T μ)‖ ≤ δ) :
    ‖addend W μ F R - W.inc μ‖ ≤ 2*δ := by
  have x : ‖(1/2:ℂ) • ((F-W.T μ)+(R-star (W.T μ)))‖ ≤ δ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_add_le_of_le a b)
      (norm_nonneg _)).trans_eq (WilsonFrame.half_step _)
  have y : ‖(1/2:ℂ) • ((F-W.T μ)-(R-star (W.T μ)))‖ ≤ δ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le_of_le a b)
      (norm_nonneg _)).trans_eq (WilsonFrame.half_step _)
  rw [addend,WilsonFrame.inc,WilsonFrame.lap,WilsonFrame.diff,
    add_sub_add_comm,sub_sub_sub_cancel_left,←smul_sub,←mul_sub,←smul_sub]
  have e : W.T μ + star (W.T μ) - (F+R) = -((F-W.T μ)+(R-star (W.T μ))) := by abel
  rw [e,smul_neg,show F - R - (W.T μ - star (W.T μ)) =
    (F-W.T μ)-(R-star (W.T μ)) by abel]
  apply (norm_add_le _ _).trans
  rw [norm_neg,two_mul]
  exact add_le_add x ((norm_mul_le_of_le (W.gamma_norm μ).le y).trans_eq (one_mul _))

end ExactContacts.Radial
