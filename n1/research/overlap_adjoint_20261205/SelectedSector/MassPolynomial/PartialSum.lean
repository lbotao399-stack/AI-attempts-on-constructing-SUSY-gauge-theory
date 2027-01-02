import MassPolynomial.Positive

/-! Retain coefficients from zero through the prescribed order. The truncated polynomial has exactly the original coefficients there, and no others. -/
namespace XuGap.MassPolynomial
noncomputable section
open scoped BigOperators

section
open Polynomial
variable {p q : ℝ[X]} (a : ∀ i, 0 ≤ p.coeff i) (b : ∀ i, 0 ≤ q.coeff i)
    (N : ℕ) (x : ℝ) (hx : 0 ≤ x)

def truncate (p : ℝ[X]) := ∑ i ∈ Finset.range (N+1), C (p.coeff i) * X^i

theorem evaluate (p : ℝ[X]) :
    eval x (truncate N p) = ∑ i ∈ Finset.range (N+1), p.coeff i * x^i := by
  rw [truncate,eval_finsetSum]
  simp

theorem coefficients (p : ℝ[X]) (i : ℕ) :
    (truncate N p).coeff i = if i ≤ N then p.coeff i else 0 := by
  unfold truncate
  simp [mul_ite,Finset.sum_ite_eq,Finset.mem_range]

include a in
theorem initial : ∀ i, 0 ≤ (truncate N p).coeff i := by
  intro i
  rw [coefficients]
  split
  · exact a _
  · exact le_rfl

include a b in
theorem mul_nonnegative : ∀ i, 0 ≤ (p*q).coeff i := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (a _) (b _))

include a in
theorem pow_nonnegative (l : ℕ) : ∀ i, 0 ≤ (p^l).coeff i := by
  induction l with
  | zero =>
    intro i
    rw [pow_zero,coeff_one]
    split <;> norm_num
  | succ l ih =>
    rw [pow_succ]
    exact mul_nonnegative ih a

theorem power_coefficients (p : ℝ[X]) (l : ℕ) :
    ∀ i ≤ N, ((truncate N p)^l).coeff i = (p^l).coeff i := by
  induction l with
  | zero => simp
  | succ l ih =>
    intro i hi
    rw [pow_succ,pow_succ,coeff_mul,coeff_mul]
    refine Finset.sum_congr rfl ?_
    intro t ht
    have e := Finset.mem_antidiagonal.mp ht
    rw [ih _ (by omega),coefficients,if_pos (by omega)]

end

/-! Derive the comparison with a truncated Pfaffian using nonnegative convolutions. The two polynomial orders are kept explicit. -/
section
open Polynomial
variable {p q : ℝ[X]} (a : ∀ i, 0 ≤ p.coeff i) (b : ∀ i, 0 ≤ q.coeff i)
    (N : ℕ) (x : ℝ) (hx : 0 ≤ x)

include hx a in
theorem truncate_nonneg : 0 ≤ eval x (truncate N p) := by
  rw [evaluate]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (a i) (pow_nonneg hx i))

include hx a in
theorem truncate_le : eval x (truncate N p) ≤ eval x p := by
  let l := max N p.natDegree
  rw [evaluate,eval_eq_sum_range' (show p.natDegree < l+1 by unfold l; omega) x]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by unfold l; omega)) (fun i _ _ => mul_nonneg (a i) (pow_nonneg hx i))

include hx a in
theorem truncate_power (l : ℕ) :
    eval x (truncate N (p^l)) ≤ (eval x (truncate N p))^l := by
  rw [← eval_pow]
  refine le_trans (le_of_eq ?_) (truncate_le (pow_nonnegative (initial a N) l) N x hx)
  rw [evaluate,evaluate]
  exact Finset.sum_congr rfl (fun i hi => by rw [power_coefficients N p l i
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))])

include a b in
theorem term (i : ℕ) : p.coeff i * q.eval 0 ≤ (p*q).coeff i := by
  rw [← coeff_zero_eq_eval_zero,coeff_mul]
  exact Finset.single_le_sum (f:=fun t : ℕ × ℕ => p.coeff t.1 * q.coeff t.2)
    (fun t _ => mul_nonneg (a _) (b _)) (Finset.mem_antidiagonal.mpr
      (show (i,0).1 + (i,0).2 = i by simp))

include a b hx in
theorem partial_lower (u : x ≤ 1) (d : p.natDegree ≤ N) (e : p.eval 1 = 1) :
    x^N * q.eval 0 ≤ eval x (truncate N (p*q)) := by
  have w : (∑ i ∈ Finset.range (N+1), p.coeff i) = 1 := by
    simpa using (eval_eq_sum_range' (Nat.lt_succ_of_le d) 1).symm.trans e
  have v : 0 ≤ q.eval 0 := by rw [← coeff_zero_eq_eval_zero]; exact b _
  rw [evaluate,← one_mul (x^N * _),← w,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [mul_comm (x^N),← mul_assoc]
  exact mul_le_mul (term a b i)
    (pow_le_pow_of_le_one hx u (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (pow_nonneg hx _) (mul_nonnegative a b i)

end

end
end XuGap.MassPolynomial
#print axioms XuGap.MassPolynomial.truncate
#print axioms XuGap.MassPolynomial.evaluate
#print axioms XuGap.MassPolynomial.coefficients
#print axioms XuGap.MassPolynomial.initial
#print axioms XuGap.MassPolynomial.mul_nonnegative
#print axioms XuGap.MassPolynomial.pow_nonnegative
#print axioms XuGap.MassPolynomial.power_coefficients
#print axioms XuGap.MassPolynomial.truncate_nonneg
#print axioms XuGap.MassPolynomial.truncate_le
#print axioms XuGap.MassPolynomial.truncate_power
#print axioms XuGap.MassPolynomial.term
#print axioms XuGap.MassPolynomial.partial_lower
