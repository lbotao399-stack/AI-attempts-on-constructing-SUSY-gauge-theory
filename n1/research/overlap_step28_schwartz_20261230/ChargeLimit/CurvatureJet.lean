import ChargeLimit.ScalarQuadratic

/-! An additive second-order functional of a real polynomial. The linear
term removes the rescaling of the additive source. -/
noncomputable section
open Polynomial
namespace ChargeLimit.Curvature
open ScalarMass (quad quad_eval)
variable {p q g h : ℝ[X]} {x y z : ℝ}

def slope (p : ℝ[X]) := p.coeff 1 / p.coeff 0

def rate (p : ℝ[X]) := p.coeff 2 / p.coeff 0 - slope p * (slope p - 1) / 2

lemma constant (p q : ℝ[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

lemma linear (p q : ℝ[X]) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma quadratic (p q : ℝ[X]) : (p*q).coeff 2 =
    p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem add (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0) :
    rate (p*q) = rate p + rate q := by
  have h : slope (p*q) = slope p + slope q := by
    rw [slope,linear,constant,slope,slope]
    field_simp
    ring
  rw [rate,h,quadratic,constant,rate,rate,slope,slope]
  field_simp
  ring

lemma rate_const (x : ℝ) : rate (C x) = 0 := by simp [rate,slope]

lemma power (n : ℕ) (hp : p.coeff 0 ≠ 0) : rate (p^n) = n * rate p := by
  induction n with
  | zero => simp [rate,slope,coeff_one]
  | succ n ih =>
    have hz : (p^n).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ hp
    rw [pow_succ,add hz hp,ih,Nat.cast_succ]
    ring

end ChargeLimit.Curvature
