import AffineLinks.Special
import AffineLinks.Radial

/-! Radial interpolation as a genuine link. Only the nonvanishing case is used on the collar. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

variable (u v : SU2) (t : ℝ)

def radius := Real.sqrt (1-loss u v t)

theorem radius_sq (h : loss u v t < 1) :
    radius u v t * radius u v t = 1-loss u v t :=
  Real.mul_self_sqrt (sub_nonneg.mpr h.le)

theorem normalizable (h : loss u v t < 1) :
    ∃ g : SU2, segment u v t = radius u v t • fundamental g := by
  apply exists_unit
  · exact linear _ _ _ _ (fund_star_adjugate u) (fund_star_adjugate v)
  · exact Real.sqrt_pos.mpr (sub_pos.mpr h)
  · rw [gram,radius_sq u v t h]

def point : SU2 :=
  if h : loss u v t < 1 then Classical.choose (normalizable u v t h) else 1

theorem normalize (h : loss u v t < 1) :
    segment u v t = radius u v t • fundamental (point u v t) := by
  rw [point,dif_pos h]
  exact Classical.choose_spec (normalizable u v t h)

theorem point_gap (h : loss u v t < 1) :
    ‖fundamental (point u v t) - segment u v t‖ = |1-radius u v t| := by
  rw [normalize u v t h,← one_smul ℝ (fundamental (point u v t))]
  rw [smul_smul,mul_one,← sub_smul, norm_smul, fund_norm_one,mul_one,Real.norm_eq_abs]

theorem loss_nonneg (h : t ∈ Icc (0:ℝ) 1) : 0 ≤ loss u v t :=
  mul_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2)) (sq_nonneg _)

theorem loss_bound :
    loss u v t ≤ (gap u v)^2/4 := by
  have z : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  exact (mul_le_mul_of_nonneg_right z (sq_nonneg _)).trans (by linarith)

end AffineLinks

#print axioms AffineLinks.radius_sq
#print axioms AffineLinks.normalizable
#print axioms AffineLinks.normalize
#print axioms AffineLinks.point_gap
#print axioms AffineLinks.loss_nonneg
#print axioms AffineLinks.loss_bound
