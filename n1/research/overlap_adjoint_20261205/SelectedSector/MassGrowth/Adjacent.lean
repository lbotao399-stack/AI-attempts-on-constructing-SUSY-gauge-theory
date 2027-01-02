import MassGrowth.Split

/-! The derivative at one counts the Gram deficit including multiplicities. The coefficient inequality follows from a divisor property of the full product. -/
namespace XuGap.MassGrowth
noncomputable section
open scoped BigOperators

section
open Polynomial
variable {ι : Type} (d : ι → ℝ) (s : Finset ι) (a : ∀ i, 0 ≤ d i) (b : ∀ i, d i ≤ 1)
local notation "B" => fun i => C (d i) + C (1-d i) * X^2
local notation "T" => ∏ i ∈ s, B i

theorem one : (T).eval 1 = 1 := by
  change evalRingHom (1:ℝ) _ = _
  rw [map_prod]
  simp

theorem slope :
    (derivative T).eval 1 = 2 * ∑ i ∈ s, (1-d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s p ih =>
    rw [Finset.prod_insert p,derivative_mul,eval_add,eval_mul,eval_mul,one,ih,
      derivative_add,derivative_C,derivative_C_mul_X_sq,Finset.sum_insert p]
    simp only [zero_add,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    ring

include a b in
theorem gram : admissible T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact short MassPolynomial.stable_one (by simp) (by simp) (by simp) (by simp [coeff_one])
  | @insert i s p ih =>
    rw [Finset.prod_insert p]
    exact product_property (factor (d i) (a i) (b i)) ih

end

/-! Read an adjacent pair of coefficients from the nonnegative differential remainder. -/
section
open Polynomial
open MassPolynomial (Aligned Stable)
variable {p q : ℝ[X]}

theorem euler (p : ℝ[X]) (j : ℕ) :
    (derivative p * X).coeff j = p.coeff j * j := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_mul_X,coeff_derivative,Nat.cast_succ]

theorem adjacent (h : positive (residual p)) (j : ℕ) :
    ((derivative p).eval 1 - j) * p.coeff j ≤ (j+2:ℝ)*p.coeff (j+2) := by
  have w := h (j+1)
  rw [residual,coeff_sub,mul_add,mul_one,pow_two,← mul_assoc (derivative p) X X,
    coeff_add,coeff_mul_X,coeff_mul_X,coeff_C_mul,euler,coeff_derivative,
    Nat.cast_succ] at w
  linarith only [w]

end

/-! The trace of the actual Wilson overlap bounds every adjacent pair of same-parity coefficients, at zero as well as nonzero vacuum weight. -/
section
open Polynomial ActualFiniteSU2OverlapU01
open MassPolynomial (pf)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (hn : 3 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "p" => pf U
local notation "N" => Fintype.card (Slot n)

include g hn even

theorem physical : positive (residual p) := by
  have a := gram d Finset.univ (ModeProduct.nonnegative D)
    (ModeProduct.interval D (ModeProduct.dirac U))
  rw [← MassPolynomial.fourth β U g even] at a
  exact a.2 p (dvd_pow_self _ (by decide)) (MassPolynomial.at_one β U g (by omega) even)

theorem derivative_one : (derivative p).eval 1 =
    ((N:ℝ) - (Matrix.trace (star D * D)).re)/2 := by
  have w := slope d Finset.univ
  rw [← MassPolynomial.fourth β U g even,derivative_pow,eval_mul,eval_mul,eval_C,eval_pow,
    MassPolynomial.at_one β U g (by omega) even,one_pow,mul_one,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at w
  rw [ModeProduct.diagonalize,PowerTrace.trace_along]
  norm_num only [Nat.cast_ofNat] at w
  linarith only [w]

theorem slope_lower : (3/49:ℝ)*(n:ℝ)^4 ≤ (derivative p).eval 1 := by
  have h := WilsonDeficit.deficit β U g hn
  rw [derivative_one β U g hn even]
  linarith only [h,WilsonDeficit.slots (n:=n)]

theorem actual (j : ℕ) :
    ((3/49:ℝ)*(n:ℝ)^4 - j) * (p).coeff j ≤ (j+2:ℝ)*(p).coeff (j+2) :=
  (mul_le_mul_of_nonneg_right (sub_le_sub (slope_lower β U g hn even) (le_refl (j:ℝ)))
    (MassPolynomial.positive β U g (by omega) even j)).trans
      (adjacent (physical β U g hn even) j)

end

end
end XuGap.MassGrowth
#print axioms XuGap.MassGrowth.one
#print axioms XuGap.MassGrowth.slope
#print axioms XuGap.MassGrowth.gram
#print axioms XuGap.MassGrowth.euler
#print axioms XuGap.MassGrowth.adjacent
#print axioms XuGap.MassGrowth.physical
#print axioms XuGap.MassGrowth.derivative_one
#print axioms XuGap.MassGrowth.slope_lower
#print axioms XuGap.MassGrowth.actual
