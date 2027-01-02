import WilsonDeficit.Deficit

/-! The exact linear and quadratic mass coefficients of a fourth power and of each Gram block. -/
namespace XuGap.WilsonDeficit
noncomputable section
open scoped BigOperators

section
open Polynomial
open MassPolynomial (pf)
variable (p q : ℝ[X])

theorem second : (p*q).coeff 2 =
    p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.antidiagonal_eq_map]
  simp [Finset.sum_range_succ,add_assoc]

theorem first_power : (p^4).coeff 1 = 4*p.coeff 0^3*p.coeff 1 := by
  rw [show p^4=p*p*(p*p) by ring]
  simp only [mul_coeff_one,mul_coeff_zero]
  ring

theorem second_power : (p^4).coeff 2 =
    4*p.coeff 0^3*p.coeff 2 + 6*p.coeff 0^2*p.coeff 1^2 := by
  rw [show p^4=p*p*(p*p) by ring]
  simp only [second,mul_coeff_one,mul_coeff_zero]
  ring

variable {ι : Type} (d : ι → ℝ) (s : Finset ι)
local notation "B" => fun i => C (d i) + C (1-d i) * X^2
local notation "T" => ∏ i ∈ s, B i

theorem first_zero : (T).coeff 1 = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert i s a ih =>
    rw [Finset.prod_insert a,mul_coeff_one,ih]
    simp only [coeff_add,coeff_C,coeff_C_mul,coeff_X_pow]
    norm_num

theorem tangent (c : ℝ) (h : ∀ i, 0 ≤ d i) :
    (T).coeff 0 * (∑ i ∈ s, (2*c-1-c^2*d i)) ≤ (T).coeff 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert i s a ih =>
    rw [Finset.prod_insert a,Finset.sum_insert a,mul_coeff_zero,second,first_zero]
    have z : 0 ≤ (∏ j ∈ s, B j).coeff 0 := by
      rw [coeff_zero_eq_eval_zero]
      change 0 ≤ evalRingHom (0:ℝ) _
      rw [map_prod]
      simpa using Finset.prod_nonneg (s:=s) (f:=d) fun i _ => h i
    have y : d i*(2*c-1-c^2*d i) ≤ 1-d i := by nlinarith [sq_nonneg (1-c*d i)]
    have a₀ : (B i).coeff 0 = d i := by
      simp only [coeff_add,coeff_C,coeff_C_mul,coeff_X_pow]; norm_num
    have a₂ : (B i).coeff 2 = 1-d i := by
      simp only [coeff_add,coeff_C,coeff_C_mul,coeff_X_pow]; norm_num
    rw [a₀,a₂,mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left ih (h i),mul_le_mul_of_nonneg_right y z]

end

/-! A pointwise lower bound on the coefficient of mass squared for the actual oriented Pfaffian. No inverse is taken on singular configurations. -/
section
open Polynomial ActualFiniteSU2OverlapU01
open MassPolynomial (pf)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (hn : 3 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "N" => Fintype.card (Slot n)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "p" => pf U

omit [NeZero n] in
theorem slots : (N:ℝ) = 12*(n:ℝ)^4 := by
  rw [Fintype.card_congr (slotOrder n),Fintype.card_fin,slotCount_eq]
  push_cast
  rfl

include g hn

theorem spectral_sum :
    (N:ℝ)/97 ≤ ∑ i, (2*(98/97:ℝ)-1-(98/97:ℝ)^2*d i) := by
  have a := deficit β U g hn
  rw [ModeProduct.diagonalize,PowerTrace.trace_along] at a
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith only [a]

include even in
theorem quadratic : (3/97:ℝ)*(n:ℝ)^4*(p).coeff 0 ≤ (p).coeff 2 := by
  have h := MassPolynomial.positive β U g (by omega) even
  rcases (h 0).eq_or_lt with z|z
  · rw [← z,mul_zero]
    exact h 2
  have e := MassPolynomial.fourth β U g even
  have b := first_zero d Finset.univ
  rw [← e,first_power] at b
  have w : (p).coeff 1 = 0 := (mul_eq_zero.mp b).resolve_left (by positivity)
  have t := tangent d Finset.univ (98/97) (ModeProduct.nonnegative D)
  rw [← e,second_power,w,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero] at t
  have a := (mul_le_mul_of_nonneg_left (spectral_sum β U g hn) (pow_pos z 4).le).trans t
  rw [slots (n:=n)] at a
  apply le_of_mul_le_mul_left _ (show 0 < 4*(p).coeff 0^3 by positivity)
  linarith only [a]

end

end
end XuGap.WilsonDeficit
#print axioms XuGap.WilsonDeficit.second
#print axioms XuGap.WilsonDeficit.first_power
#print axioms XuGap.WilsonDeficit.second_power
#print axioms XuGap.WilsonDeficit.first_zero
#print axioms XuGap.WilsonDeficit.tangent
#print axioms XuGap.WilsonDeficit.slots
#print axioms XuGap.WilsonDeficit.spectral_sum
#print axioms XuGap.WilsonDeficit.quadratic
