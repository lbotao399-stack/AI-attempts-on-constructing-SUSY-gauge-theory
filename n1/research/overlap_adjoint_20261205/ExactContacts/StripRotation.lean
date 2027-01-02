import ExactContacts.GaugeTube
import ExactContacts.GaugeCost

/-!
# A single integrable majorant for all small simultaneous trial rotations
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open XuGap.MagneticGrid LatticeMove Radial Marked

theorem product_change (u v w z : SU2) :
    ‖fundamental (u*v) - fundamental (w*z)‖ ≤
    ‖fundamental u - fundamental w‖ + ‖fundamental v - fundamental z‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fundamental (w*v)) _).trans_eq ?_
  rw [chord_right,chord_left]

variable {W : Config n}

theorem plaq_change (a : ∀ l, ‖(1:Mat2)-fundamental (W l)‖ ≤ 4/R)
    (U : Config n) (l : Link n) :
    ‖fundamental (timeFace l U) - fundamental (timeFace l (W*U))‖ ≤ 16/R := by
  have e (j : Link n) : ‖fundamental (U j)-fundamental ((W*U) j)‖ ≤ 4/R := by
    have b := chord_right (U j) 1 (W j)
    rw [one_mul,show fundamental 1 = 1 from rfl] at b
    exact b.trans_le (a j)
  have b (j : Link n) : ‖fundamental (U j)⁻¹-fundamental ((W*U) j)⁻¹‖ ≤ 4/R :=
    (chord_inverse _ _).trans_le (e j)
  unfold timeFace plaq
  refine (product_change _ _ _ _).trans ?_
  refine (add_le_add ((product_change _ _ _ _).trans
    (add_le_add ((product_change _ _ _ _).trans (add_le_add (e _) (e _))) (b _))) (b _)).trans_eq ?_
  ring

theorem gaussian_change (a : ∀ l, ‖(1:Mat2)-fundamental (W l)‖ ≤ 4/R)
    (p : 1 ≤ R) (U : Config n) (l : Link n) :
    gaussian R (timeFace l (W*U)) ≤ Real.exp 128 * gaussian (R/2) (timeFace l U) := by
  have h := (norm_sub_le_norm_sub_add_norm_sub (1:Mat2)
    (fundamental (timeFace l (W*U))) (fundamental (timeFace l U))).trans
      (add_le_add_left ((norm_sub_rev _ _).trans_le (plaq_change a U l)) _)
  have y := mul_le_mul_of_nonneg_left h (zero_le_one.trans p)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : R ≠ 0)] at y
  have q := pow_le_pow_left₀ (by positivity) y 2
  rw [gaussian,gaussian,←Real.exp_add,Real.exp_le_exp]
  nlinarith only [q,sq_nonneg (R * ‖(1:Mat2)-fundamental (timeFace l (W*U))‖ - 16)]

end ExactContacts.Fluctuation
