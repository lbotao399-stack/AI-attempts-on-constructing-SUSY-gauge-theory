import WilsonDeficit.Scale

/-! A coefficientwise differential inequality closed under multiplication of normalized quadratic factors. -/
namespace XuGap.MassGrowth
noncomputable section
open scoped BigOperators

section
open Polynomial
open MassPolynomial (Aligned Stable)
variable {p q : ℝ[X]}

def residual (p : ℝ[X]) : ℝ[X] :=
  derivative p * (1+X^2) - C ((derivative p).eval 1) * p * X

def positive (p : ℝ[X]) : Prop := ∀ i, 0 ≤ p.coeff i

theorem product (a : p.eval 1 = 1) (b : q.eval 1 = 1) :
    residual (p*q) = residual p * q + p * residual q := by
  simp only [residual,derivative_mul,eval_add,eval_mul,a,b,mul_one,one_mul,map_add]
  ring

theorem multiplication (a : p.eval 1 = 1) (b : q.eval 1 = 1)
    (h : positive p) (k : positive q) (s : positive (residual p)) (t : positive (residual q)) :
    positive (residual (p*q)) := by
  intro j
  rw [product a b,coeff_add]
  exact add_nonneg (MassPolynomial.mul_nonnegative s k j) (MassPolynomial.mul_nonnegative h t j)

theorem two (s : p.natDegree ≤ 2) (w : p.coeff 1 = 0) :
    p = C (p.coeff 0) + C (p.coeff 2) * X^2 := by
  have a := as_sum_range_C_mul_X_pow' p (show p.natDegree < 3 by omega)
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,w,pow_zero,map_zero,
    zero_mul,mul_one,zero_add,add_zero] using a

theorem quadratic (s : p.natDegree ≤ 2) (w : p.coeff 1 = 0)
    (a : p.eval 1 = 1) (h : positive p) : positive (residual p) := by
  have u := two s w
  set x := p.coeff 0
  set y := p.coeff 2
  have d : x + y = 1 := by rw [u] at a; simpa using a
  have e : C x + C y = (1:ℝ[X]) := by rw [← map_add,d,map_one]
  have f : residual p = C (2*y^2)*X^1 + C (2*x*y)*X^3 := by
    rw [u]
    simp only [residual,derivative_add,derivative_C,derivative_C_mul_X_sq,
      zero_add,eval_mul,eval_C,eval_X,mul_one,map_mul,map_pow,map_ofNat,eval_ofNat]
    linear_combination -(2*C y*X) * e - (2*C y*X^3) * e
  intro i
  rw [f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  have b : 0 ≤ x := h 0
  have c : 0 ≤ y := h 2
  split_ifs <;> positivity

end

/-! Each normalized divisor obeys the coefficient inequality. Treat the variable separately so that the argument includes singular sectors. -/
section
open Polynomial
open MassPolynomial (Aligned Stable)
variable {p q : ℝ[X]}

def admissible (p : ℝ[X]) : Prop :=
  Stable p ∧ ∀ q : ℝ[X], q ∣ p → q.eval 1 = 1 →
    positive (residual q)

theorem inherit (a : positive p) (b : positive q)
    (u : 0 < (p*q).coeff 0) (v : (p*q).coeff 1 = 0) :
    0 < p.coeff 0 ∧ p.coeff 1 = 0 := by
  rw [mul_coeff_zero] at u
  rw [mul_coeff_one] at v
  have t := pos_of_mul_pos_right u (a 0)
  refine ⟨pos_of_mul_pos_left u (b 0),le_antisymm ?_ (a _)⟩
  apply le_of_mul_le_mul_right _ t
  rw [zero_mul]
  linarith only [v,mul_nonneg (a 0) (b 1)]

theorem product_property (a : admissible p) (b : admissible q) : admissible (p*q) := by
  refine ⟨MassPolynomial.stable_mul a.1 b.1,?_⟩
  intro f d e
  obtain ⟨x,y,h,k,j⟩ := exists_dvd_and_dvd_of_dvd_mul d
  have t : x.eval 1 * y.eval 1 = 1 := by rw [← eval_mul,← j,e]
  let A := C (y.eval 1) * x
  let B := C (x.eval 1) * y
  have g : A * B = f := by
    unfold A B
    rw [mul_mul_mul_comm,mul_comm (C (y.eval 1)),← map_mul,t,map_one,one_mul,j]
  have a₀ : A.eval 1 = 1 := by unfold A; rw [eval_mul,eval_C,mul_comm,t]
  have b₀ : B.eval 1 = 1 := by unfold B; rw [eval_mul,eval_C,t]
  have a₁ : A ∣ p := by
    refine dvd_trans ⟨C (x.eval 1),?_⟩ h
    unfold A
    rw [mul_comm _ x,mul_assoc,← map_mul,mul_comm (y.eval 1),t,map_one,mul_one]
  have b₁ : B ∣ q := by
    refine dvd_trans ⟨C (y.eval 1),?_⟩ k
    unfold B
    rw [mul_comm _ y,mul_assoc,← map_mul,t,map_one,mul_one]
  have a₂ : positive A := BalancedMass.normalized (a.1 x h) t
  have b₂ : positive B := BalancedMass.normalized (b.1 y k) ((mul_comm _ _).trans t)
  rw [← g]
  exact multiplication a₀ b₀ a₂ b₂
    (a.2 A a₁ a₀) (b.2 B b₁ b₀)


theorem short (t : Stable p) (e : p.eval 1 = 1) (s : p.natDegree ≤ 2)
    (u : 0 < p.coeff 0) (v : p.coeff 1 = 0) : admissible p := by
  have z : p ≠ 0 := by intro a; simp [a] at e
  refine ⟨t,?_⟩
  intro f d b
  have l := (natDegree_le_of_dvd d z).trans s
  have h : positive f := by
    intro j
    have y := t _ d j
    rwa [b,one_mul] at y
  obtain ⟨g,rfl⟩ := d
  rw [eval_mul,b,one_mul] at e
  have k : positive g := by
    intro j
    have y := t _ (dvd_mul_left g f) j
    rwa [e,one_mul] at y
  exact quadratic l (inherit h k u v).2 b h

theorem variable_property : admissible X := by
  refine ⟨MassPolynomial.variable_stable,?_⟩
  intro f d e
  have h : positive f := by
    intro j
    have y := MassPolynomial.variable_stable _ d j
    rwa [e,one_mul] at y
  obtain ⟨g,w⟩ := d
  have z : f*g ≠ 0 := by rw [← w]; exact X_ne_zero
  have s := congrArg natDegree w
  rw [natDegree_X,natDegree_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at s
  by_cases l : f.natDegree = 0
  · exact quadratic (by omega) (coeff_eq_zero_of_natDegree_lt (by omega)) e h
  have r : g.eval 1 = 1 := by
    have z₀ := congrArg (eval 1) w
    rwa [eval_mul,e,one_mul,eval_X,eq_comm] at z₀
  have y : g = 1 := by
    have b := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
    rw [b,eval_C] at r
    rw [b,r,map_one]
  rw [y,mul_one] at w
  rw [← w]
  intro j
  have q : residual X = 1 := by simp [residual]; ring
  rw [q,coeff_one]
  split <;> norm_num

theorem factor (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) :
    admissible (C x + C (1-x)*X^2) := by
  rcases a.eq_or_lt with e|e
  · rw [← e]
    simpa [pow_two] using product_property variable_property variable_property
  refine short (MassPolynomial.factor _ a b) (by simp) ?_ ?_ ?_
  · exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  · simpa only [coeff_zero_eq_eval_zero,eval_add,eval_C,eval_mul,eval_pow,
      eval_X,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using e
  simp only [coeff_add,coeff_C,coeff_C_mul,coeff_X_pow]
  norm_num

end

end
end XuGap.MassGrowth
#print axioms XuGap.MassGrowth.residual
#print axioms XuGap.MassGrowth.positive
#print axioms XuGap.MassGrowth.product
#print axioms XuGap.MassGrowth.multiplication
#print axioms XuGap.MassGrowth.two
#print axioms XuGap.MassGrowth.quadratic
#print axioms XuGap.MassGrowth.admissible
#print axioms XuGap.MassGrowth.inherit
#print axioms XuGap.MassGrowth.product_property
#print axioms XuGap.MassGrowth.short
#print axioms XuGap.MassGrowth.variable_property
#print axioms XuGap.MassGrowth.factor
