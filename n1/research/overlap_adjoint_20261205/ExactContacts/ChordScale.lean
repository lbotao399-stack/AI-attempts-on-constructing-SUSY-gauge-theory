import ExactContacts.RadialLink

/-!
# Lipschitz variation of the radial normalization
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

theorem scale_bounds : 1/4 ≤ scale u t ∧ scale u t ≤ 1 := by
  have ht : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1/4).trans h.1
  have st := sub_nonneg.mpr h.2
  have lt : t*(1-t)*‖(1:Mat2)-fundamental u‖^2 ≤ (1:ℝ)*1*(1/4)^2 := by
    gcongr
    exact h.2
    exact sub_le_self _ ht
  unfold scale
  constructor
  · linarith
  exact sub_le_self _ (by positivity)

theorem scale_positive : 0 < scale u t := by
  exact (by norm_num : 0 < (1/4:ℝ)).trans_le (scale_bounds h a).1

theorem root_bounds : 1/2 ≤ rootScale u t ∧ rootScale u t ≤ 1 := by
  have b := scale_bounds h a
  have i : rootScale u t ^ 2 = scale u t := Real.sq_sqrt (scale_positive h a).le
  have j : 0 ≤ rootScale u t := Real.sqrt_nonneg _
  constructor <;> nlinarith [b.1,b.2]

theorem root_change (b : ‖(1:Mat2)-fundamental v‖ ≤ 1/4) :
    |rootScale u t - rootScale v t| ≤ (t/2) * ‖fundamental u-fundamental v‖ := by
  have e := abs_norm_sub_norm_le (1-fundamental u) (1-fundamental v)
  rw [sub_sub_sub_cancel_left,norm_sub_rev (fundamental v)] at e
  have ht : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1/4).trans h.1
  have st := sub_nonneg.mpr h.2
  have k : 1 ≤ rootScale u t + rootScale v t := by linarith [(root_bounds h a).1,(root_bounds h b).1]
  have diff (x y : ℝ) : x^2-y^2 = (x-y)*(x+y) := by ring
  apply (le_mul_of_one_le_right (abs_nonneg _) k).trans
  rw [←abs_of_nonneg (zero_le_one.trans k),←abs_mul,←diff,
    show rootScale u t ^ 2 = _ from Real.sq_sqrt (scale_positive h a).le,
    show rootScale v t ^ 2 = _ from Real.sq_sqrt (scale_positive h b).le,
    scale,scale,sub_sub_sub_cancel_left,←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg ht st),
    abs_sub_comm,diff,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ t*1 * (‖fundamental u-fundamental v‖ * (1/2)) := by
      gcongr
      · exact sub_le_self _ ht
      linarith
    _ = _ := by ring

end ExactContacts.Radial
