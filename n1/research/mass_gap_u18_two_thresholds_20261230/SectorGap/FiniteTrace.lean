import SectorGap.ColumnTransport

/-!
# Finite stress tolerance with the original volume and bare units

Take the contrast with the ratio at the cutoff, before bounding the
two stress remainders. The common scalar drops out exactly. The
two remaining errors carry the same intensive tolerance.
-/

noncomputable section
namespace SectorGap.FiniteCell

variable {a c R V S x T A P D q ε : ℝ}

structure Errors (a c R V T D q ε : ℝ) : Prop where
  contact : |a*T - (4*R*V)*q| ≤ 4*R*V*ε
  remainder : |a*D| ≤ c*(4*R*V)*ε

theorem contact_sum (θ : Fin 4 → ℝ)
    (h : ∀ μ, |a * θ μ - R*V*q| ≤ R*V*ε) :
    |a * ∑ μ, θ μ - (4*R*V)*q| ≤ 4*R*V*ε := by
  rw [Fin.sum_univ_four,abs_le]
  constructor <;> linarith only [abs_le.mp (h 0),abs_le.mp (h 1),abs_le.mp (h 2),abs_le.mp (h 3)]

theorem Errors.of_parts
    (ct : |a*T - (4*R*V)*q| ≤ 4*R*V*ε)
    (scale : |a*(x+c)*T| ≤ c*(4*R*V)*ε)
    (plain : |a*R*A| ≤ c*(4*R*V)*ε)
    (magnetic : |a*P| ≤ c*(4*R*V)*ε)
    (eq : D = (x+c)*T + (P-R*A)) :
    Errors a c R V T D q (3*ε) := by
  constructor
  · linarith only [ct,abs_nonneg (a*T - 4*R*V*q)]
  rw [eq,abs_le]
  constructor <;> linarith only [abs_le.mp scale,abs_le.mp plain,abs_le.mp magnetic]

theorem Errors.control (u : Errors a c R V T D q ε)
    (hc : 0 < c) (hr : 0 < R) (hv : 0 < V)
    (h : -S = -c*T + D) :
    |a * (S / (c * (4*R*V))) - q| ≤ 2*ε := by
  have p : 0 < c * (4*R*V) := by positivity
  rw [← mul_div_assoc,div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp u.contact).1 hc.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp u.contact).2 hc.le
  have i : a*S - c*(4*R*V)*q = c*(a*T-(4*R*V)*q) - a*D := by
    linear_combination -a*h
  rw [i,abs_le]
  constructor <;> linarith only [h₁,h₂,abs_le.mp u.remainder]

theorem units (R V S : ℝ) :
    3 / (4 * Real.pi^2) * (S / R) / V = S / ((Real.pi^2/3) * (4*R*V)) := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

variable {W a₀ C e : ℝ}

theorem absolute_energy (pw : 1 ≤ W) (pp : 0 < a₀)
    (low : a₀ ≤ a * W) (mass : |q| ≤ 4*(C*W)) (fit : |a*e-q| ≤ 2*1) :
    |e| ≤ ((4*C+2)/a₀) * W^2 := by
  have wp := zero_lt_one.trans_le pw
  have pa := pos_of_mul_pos_left (pp.trans_le low) wp.le
  have k := abs_sub_le (a*e) q 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos pa] at k
  have t : a * |e| ≤ (4*C+2)*W := by linarith only [k,pw,mass,fit]
  have u := mul_le_mul_of_nonneg_left low (abs_nonneg e)
  rw [div_mul_eq_mul_div,le_div_iff₀ pp]
  linarith only [u,mul_le_mul_of_nonneg_left t wp.le]

theorem sign_energy (pw : 0 < W) (pp : 0 < a₀) (low : a₀ ≤ a * W)
    (fit : |a*e-q| ≤ 2*ε) (rp : -q ≤ 84772*ε) (he : 0 < ε) :
    -e ≤ 84774*ε*W / a₀ := by
  rw [le_div_iff₀ pp]
  by_cases n : 0 ≤ -e
  · have z : -e*a ≤ 84774*ε := by linarith only [rp,(abs_le.mp fit).1]
    linarith only [mul_le_mul_of_nonneg_left low n,mul_le_mul_of_nonneg_right z pw.le]
  exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp n).le pp.le).trans (by positivity)

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.contact_sum
#print axioms SectorGap.FiniteCell.Errors.of_parts
#print axioms SectorGap.FiniteCell.Errors.control
#print axioms SectorGap.FiniteCell.units
#print axioms SectorGap.FiniteCell.absolute_energy
#print axioms SectorGap.FiniteCell.sign_energy
