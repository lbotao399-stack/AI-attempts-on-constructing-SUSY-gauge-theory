import ExactContacts.ChordScale

/-!
# An inverse chord bound with constants independent of the volume
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}

variable (h : t ∈ Icc (1/4:ℝ) 1) (a : ‖(1:Mat2)-fundamental u‖ ≤ 1/4)
include h a

theorem chord_price (b : ‖(1:Mat2)-fundamental v‖ ≤ 1/4) :
    ‖fundamental u-fundamental v‖ ≤ 8 * ‖fundamental (move u t)-fundamental (move v t)‖ ∧
    ‖fundamental (move u t)-fundamental (move v t)‖ ≤ 3 * ‖fundamental u-fundamental v‖ := by
  have ht : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1/4).trans h.1
  let A := (rootScale u t : ℂ) • (fundamental (move u t)-fundamental (move v t))
  let B := (↑(rootScale u t - rootScale v t) : ℂ) • fundamental (move v t)
  have e : A+B = (t:ℂ) • (fundamental u-fundamental v) := by
    dsimp only [A,B]
    rw [Complex.ofReal_sub,smul_sub,sub_smul,sub_add_sub_cancel,
      reconstruct (scale_positive h a),reconstruct (scale_positive h b),
      chord,chord,add_sub_add_left_eq_sub,smul_sub]
  have na : ‖A‖ = rootScale u t * ‖fundamental (move u t)-fundamental (move v t)‖ := by
    unfold A
    rw [norm_smul,Complex.norm_of_nonneg (show 0 ≤ rootScale u t from Real.sqrt_nonneg _)]
  have nb : ‖B‖ ≤ (t/2) * ‖fundamental u-fundamental v‖ := by
    unfold B
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,fund_norm_one,mul_one]
    exact root_change h a b
  have r := norm_add_le A B
  have s := norm_sub_le (A+B) B
  rw [add_sub_cancel_right] at s
  rw [na,e,norm_smul,Complex.norm_of_nonneg ht] at r s
  have j := root_bounds h a
  constructor
  · linarith only [r,nb,mul_le_mul_of_nonneg_right j.2
      (norm_nonneg (fundamental (move u t)-fundamental (move v t))),
      mul_le_mul_of_nonneg_right h.1 (norm_nonneg (fundamental u-fundamental v))]
  linarith only [s,nb,mul_le_mul_of_nonneg_right j.1
    (norm_nonneg (fundamental (move u t)-fundamental (move v t))),
    mul_le_mul_of_nonneg_right h.2 (norm_nonneg (fundamental u-fundamental v))]

theorem move_distance :
    ‖(1:Mat2)-fundamental (move u t)‖ ≤ 3 * ‖(1:Mat2)-fundamental u‖ := by
  have e : move 1 t = 1 := by
    apply XuGap.ActualSU2HaarU01.mat_injective
    change fundamental (move 1 t) = fundamental 1
    rw [move_matrix (by simp [scale,fund_one]),fund_one]
    simp [scaled,rootScale,scale,chord,fund_one,←add_smul, -Complex.coe_smul]
  simpa only [e,fund_one] using (chord_price h (u:=1) (by simp [fund_one]) a).2

end ExactContacts.Radial
