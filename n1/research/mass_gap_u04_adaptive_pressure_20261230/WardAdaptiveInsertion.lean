import XuGap.WardAdaptiveFlux

/-!
# One degree pays one effective count, including saturation and ties
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

theorem capacity {b : ℝ} (hb : 0 < b) (k : ℕ) (u : Finset I) :
    (∑ i ∈ u, (fraction A p b i * (if u.card ≤ k then 1 else 0) +
      1 * (1-fraction A p b i) * (if u.card-1 ≤ k then 1 else 0))) ≤
        ((k:ℝ)+1) * (if u.card ≤ k+1 then 1 else 0) := by
  by_cases h : u.card ≤ k+1
  · rw [if_pos h,mul_one]
    calc
      _ ≤ ∑ _i ∈ u, (1:ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [if_pos (show u.card-1 ≤ k by omega)]
        split <;> linarith [(fraction_range A p b hb i).1]
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast h
  simp [h, show ¬ u.card ≤ k by omega, show ¬ u.card-1 ≤ k by omega]

theorem retained_ite (b : ℝ) (k : ℕ) :
    retained A p k b =
      ∑ u : Finset I, monomial A p b u * (if u.card ≤ k then 1 else 0) := by
  simp [retained,mul_ite]

theorem insertion {b : ℝ} (hb : 0 < b) (k : ℕ) :
    count A p b * retained A p k b ≤ ((k:ℝ)+1) * retained A p (k+1) b := by
  rw [retained_ite,retained_ite,flux A p hb (show b^(2*p) = 1*b^(2*p) by simp)
    (fun a => if a≤k then 1 else 0),Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  exact (mul_le_mul_of_nonneg_left (capacity A p hb k u) (monomial_nn _ _ _ _)).trans_eq (by ring)

theorem effective_power {b : ℝ} (hb : 0 < b) (q : ℕ) :
    count A p b ^ q * retained A p 0 b ≤ (q.factorial:ℝ) * retained A p q b := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left ih (count_range A p b hb).1).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (insertion A p hb k)
      (by positivity : 0 ≤ (k.factorial:ℝ))).trans_eq (by ring)

#print axioms XuGap.WardAdaptive.capacity
#print axioms XuGap.WardAdaptive.retained_ite
#print axioms XuGap.WardAdaptive.insertion
#print axioms XuGap.WardAdaptive.effective_power

end XuGap.WardAdaptive
