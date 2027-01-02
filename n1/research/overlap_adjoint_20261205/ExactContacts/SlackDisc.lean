import ExactContacts.WilsonDisc

/-!
# The radius leaves a common binomial series majorant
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
variable [NeZero n] (p : Usable r) (a : U ∈ patch 1 r) (h : ‖z‖ < 2)
include p a h

theorem h_norm : ‖hamiltonian W U z‖ ≤ 14 := by
  have y := norm_sub_le_of_le (h_change W p a h) (show ‖-W.H‖ ≤ 13 by
    rw [norm_neg]
    exact center_norm W)
  rw [sub_neg_eq_add,sub_add_cancel] at y
  exact y.trans (by norm_num)

theorem slack_change :
    ‖slack (hamiltonian W U z) - slack W.H‖ ≤ 1/2048 := by
  let T := hamiltonian W U z
  have l := norm_add_le_of_le
    (norm_mul_le_of_le (h_norm W p a h) (h_change W p a h))
    (norm_mul_le_of_le (h_change W p a h) (center_norm W))
  have g : T * (T - W.H) + (T - W.H) * W.H = T^2 - W.H^2 := by
    rw [mul_sub,sub_mul,sub_add_sub_cancel,pow_two,pow_two]
  rw [g] at l
  rw [slack,slack,sub_sub_sub_cancel_left,norm_sub_rev,←smul_sub,norm_smul]
  refine (mul_le_mul_of_nonneg_left l (norm_nonneg _)).trans ?_
  norm_num

theorem slack_safe (e : ‖slack W.H‖ ≤ 1023/1024) :
    ‖slack (hamiltonian W U z)‖ ≤ 2047/2048 := by
  have j := norm_add_le_of_le (slack_change W p a h) e
  rw [sub_add_cancel] at j
  exact j.trans (by norm_num)

end ExactContacts.Radial
