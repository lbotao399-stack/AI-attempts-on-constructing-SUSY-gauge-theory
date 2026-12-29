import ResidualLaw.SeaRapid
import ResidualLaw.SeaFromPairs

/-! Explicit positive-mass loss after contracting the one-row
hypotheses. Each unchanged line loses one power of rho. A changed
line loses only the square root. -/
noncomputable section
open Filter Real Topology
namespace XuGap
set_option maxHeartbeats 2600000
variable {θ L : ℝ}

open PositiveHistory Finset

def sea_comparison_rate (d : ℕ) (P ρ T : ℝ) :=
  ((plans d).card:ℝ) * (2*(d:ℝ)) * 3 * P^(2*(d-1)+3) *
    ρ^(-(((d-1:ℕ):ℝ) + 1/2)) * T

theorem sea_budget_squared {a ρ T : ℝ} (ha : 0 < a) (hr : 0 < ρ)
    (hr1 : ρ ≤ 1) (hm : a*ρ ≤ 1) (hT : a ≤ T) (P : ℝ) :
    (2*(Real.sqrt a * P))^2 + (1+a*ρ)/(a*ρ) * (P^2*T^2) ≤
      (3*P*T / Real.sqrt (a*ρ))^2 := by
  have u : a * (a * ρ) ≤ T^2 := by
    rw [← mul_assoc,← pow_two]
    exact (mul_le_of_le_one_right (sq_nonneg _) hr1).trans (pow_le_pow_left₀ ha.le hT 2)
  have v := mul_le_mul_of_nonneg_right u (sq_nonneg P)
  have w := mul_le_mul_of_nonneg_right hm (mul_nonneg (sq_nonneg P) (sq_nonneg T))
  rw [div_pow,Real.sq_sqrt (mul_pos ha hr).le,mul_pow,mul_pow,Real.sq_sqrt ha.le]
  field_simp
  apply (div_le_div_iff_of_pos_right (mul_pos ha hr)).mpr
  nlinarith only [v,w,mul_nonneg (sq_nonneg P) (sq_nonneg T)]

theorem sea_rate_identity (s : ActualU1ResidualStage) (hr : 0 < s.rho)
    (d : ℕ) (P T : ℝ) :
    rowFactor s d P (Real.sqrt s.reference.spacing * P) *
      (∑ _ : Fin (2*d), 3*P*T / Real.sqrt s.mass) =
      sea_comparison_rate d P s.rho T := by
  have ha := s.reference.spacing_pos
  have e : (Real.sqrt s.reference.spacing * P)^2 / s.mass = P^2 / s.rho := by
    rw [mul_pow,Real.sq_sqrt ha.le,ActualU1ResidualStage.mass]
    field_simp
    ring
  have a := Real.sqrt_pos.mpr ha
  have b := Real.sqrt_pos.mpr hr
  rw [rowFactor,e,sea_comparison_rate,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Real.rpow_neg hr.le,Real.rpow_add hr,Real.rpow_natCast,← Real.sqrt_eq_rpow,
    ActualU1ResidualStage.mass,Real.sqrt_mul ha.le,div_pow,pow_add,pow_mul]
  push_cast
  field_simp
  ring

def sea_sharp_scale (L θ a : ℝ) (N : ℕ) :=
  L^(-((1/8:ℝ)*(sea_u θ N:ℝ))) + a^(2/5:ℝ)

theorem sea_sharp_spacing (hL : 1 < L) (θ : ℝ) (N : ℕ) {a : ℝ} (ha : 0 < a)
    (h : a ≤ 1) : a ≤ sea_sharp_scale L θ a N := by
  refine le_add_of_nonneg_of_le (Real.rpow_nonneg (zero_lt_one.trans hL).le _) ?_
  exact (Real.rpow_one a).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_ge ha h (by norm_num))

theorem sea_sharp_square (hL : 1 < L) (θ : ℝ) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    L^(-((1/4:ℝ)*(sea_u θ N:ℝ))) + a^(4/5:ℝ) ≤ (sea_sharp_scale L θ a N)^2 := by
  have l : 0 < L := zero_lt_one.trans hL
  rw [sea_sharp_scale,add_sq,← Real.rpow_mul_natCast l.le,← Real.rpow_mul_natCast ha.le,
    show -((1/8:ℝ)*(sea_u θ N:ℝ))*(2:ℕ) = -((1/4:ℝ)*(sea_u θ N:ℝ)) by push_cast; ring,
    show (2/5:ℝ)*(2:ℕ) = 4/5 by norm_num]
  exact add_le_add_right (le_add_of_nonneg_right (by positivity)) _

#print axioms XuGap.sea_comparison_rate
#print axioms XuGap.sea_budget_squared
#print axioms XuGap.sea_rate_identity
#print axioms XuGap.sea_sharp_scale
#print axioms XuGap.sea_sharp_spacing
#print axioms XuGap.sea_sharp_square
end XuGap
