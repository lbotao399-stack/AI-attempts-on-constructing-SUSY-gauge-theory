import AffineLinks.Normalize

/-! The normalization error vanishes at the endpoints and is quadratic in the original edge distance. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

variable (u v : SU2) (t : ℝ)

theorem radial_formula (h : loss u v t < 1) :
    fundamental (point u v t) = (radius u v t)⁻¹ • segment u v t := by
  have e : 0 < radius u v t := Real.sqrt_pos.mpr (sub_pos.mpr h)
  rw [normalize u v t h, smul_smul, inv_mul_cancel₀ e.ne',one_smul]

theorem gap_nonneg : 0 ≤ gap u v := norm_nonneg _

theorem safe (d : gap u v ≤ 1) : loss u v t < 1 := by
  apply (loss_bound u v t).trans_lt
  nlinarith [gap_nonneg u v]

theorem radius_bounds (ht : t ∈ Icc (0:ℝ) 1) (d : gap u v ≤ 1) :
    radius u v t ∈ Ioc (0:ℝ) 1 := by
  have e := safe u v t d
  refine ⟨Real.sqrt_pos.mpr (sub_pos.mpr e),?_⟩
  nlinarith [radius_sq u v t e,loss_nonneg u v t ht]

theorem normalize_cost (ht : t ∈ Icc (0:ℝ) 1) (d : gap u v ≤ 1) :
    ‖fundamental (point u v t) - segment u v t‖ ≤ loss u v t := by
  have h := radius_bounds u v t ht d
  rw [point_gap u v t (safe u v t d),abs_of_nonneg (sub_nonneg.mpr h.2)]
  nlinarith [radius_sq u v t (safe u v t d),mul_le_mul_of_nonneg_left h.2 h.1.le]

theorem quadratic_cost (ht : t ∈ Icc (0:ℝ) 1) (d : gap u v ≤ 1) :
    ‖fundamental (point u v t) - segment u v t‖ ≤ (gap u v)^2/4 :=
  (normalize_cost u v t ht d).trans (loss_bound u v t)

theorem segment_bound (ht : t ∈ Icc (0:ℝ) 1) :
    ‖segment u v t‖ ≤ 1 :=
  norm_blend (fund_norm_one u).le (fund_norm_one v).le ht

end AffineLinks

#print axioms AffineLinks.radial_formula
#print axioms AffineLinks.gap_nonneg
#print axioms AffineLinks.safe
#print axioms AffineLinks.radius_bounds
#print axioms AffineLinks.normalize_cost
#print axioms AffineLinks.quadratic_cost
#print axioms AffineLinks.segment_bound
