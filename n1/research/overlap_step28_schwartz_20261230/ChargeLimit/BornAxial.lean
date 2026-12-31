import ChargeLimit.BornDeriv
import ChargeLimit.BornTrace

/-! The two terms in the divergence of the radial part of S.
The derivative of the two slash factors contributes twice. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}

lemma rad_step (h : x ≠ 0) (n : ℕ) : radius x * rad (n+1) x = rad n x := by
  rw [rad,rad,pow_succ,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (radius_ne h),one_mul]

lemma weighted_Q (x : Space) (M : Mat) :
    ∑ μ, coord x μ • dQ M μ x = (2:ℂ) • Q M x := by
  simp only [dQ,smul_add,Finset.sum_add_distrib,weighted_left,weighted_right]
  rw [Q,two_smul]

lemma axial_coeff (hx : x ≠ 0) :
    ∑ μ, (rad 5 x + coord x μ * (-10 * coord x μ * rad 6 x)) = -6 * rad 5 x := by
  have he (μ) : coord x μ * (-10 * coord x μ * rad 6 x) =
      -10 * (coord x μ * coord x μ) * rad 6 x := by ring
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← radius_eq,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_assoc (-10:ℂ),rad_step hx 5]
  push_cast
  ring

theorem axial_sum (hx : x ≠ 0) (M : Mat) :
    ∑ μ, dAxial M μ x = (-4 * rad 5 x) • Q M x := by
  have e : ∑ μ, (coord x μ * rad 5 x) • dQ M μ x =
      rad 5 x • ∑ μ, coord x μ • dQ M μ x := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul,mul_comm]
  simp only [dAxial,Finset.sum_add_distrib]
  rw [e,weighted_Q,← Finset.sum_smul,axial_coeff hx,smul_smul,← add_smul]
  congr 1
  ring

end ChargeLimit.Born
