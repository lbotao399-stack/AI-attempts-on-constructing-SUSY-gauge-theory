import MassPolynomial.Pfaffian

/-! Keep the sign of each factor at one while splitting a real polynomial divisor. This eliminates any choice of unit in the factorization. -/
namespace XuGap.MassPolynomial
noncomputable section
open scoped BigOperators

section
open Polynomial
variable {p q : ℝ[X]}

def Aligned (p : ℝ[X]) : Prop := ∀ j : ℕ, 0 ≤ p.eval 1 * p.coeff j
def Stable (p : ℝ[X]) : Prop := ∀ q : ℝ[X], q ∣ p → Aligned q

theorem aligned_constant (a : ℝ) : Aligned (C a) := by
  intro j
  rw [eval_C,coeff_C]
  split
  · exact mul_self_nonneg _
  · simp

theorem aligned_mul (a : Aligned p) (b : Aligned q) : Aligned (p*q) := by
  intro j
  rw [eval_mul,coeff_mul,Finset.mul_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [mul_mul_mul_comm]
  exact mul_nonneg (a _) (b _)

theorem stable_mul (a : Stable p) (b : Stable q) : Stable (p*q) := by
  intro w d
  obtain ⟨f,h,u,v,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul d
  exact aligned_mul (a _ u) (b _ v)

theorem stable_one : Stable 1 := by
  intro q d
  obtain ⟨a,_,e⟩ := Polynomial.isUnit_iff.mp (isUnit_of_dvd_one d)
  rw [← e]
  exact aligned_constant _

theorem stable_prod {ι : Type} (s : Finset ι) (f : ι → ℝ[X])
    (h : ∀ i, Stable (f i)) : Stable (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact stable_one
  | @insert i s a ih => rw [Finset.prod_insert a]; exact stable_mul (h i) ih

theorem of_constant (a : p.natDegree = 0) : Aligned p := by
  obtain ⟨c,e⟩ := natDegree_eq_zero.mp a
  rw [← e]
  exact aligned_constant _

theorem remove_constant (a : Aligned p) (z : p ≠ 0)
    (t : ℝ[X]) (e : p = q * t) (d : t.natDegree = 0) : Aligned q := by
  obtain ⟨c,b⟩ := natDegree_eq_zero.mp d
  rw [← b] at e
  have f : c ≠ 0 := by
    intro h
    rw [h,map_zero,mul_zero] at e
    exact z e
  have y : q = C (c⁻¹) * p := by
    rw [e,mul_left_comm,← map_mul,inv_mul_cancel₀ f,map_one,mul_one]
  rw [y]
  exact aligned_mul (aligned_constant _) a

theorem linear (a : Aligned p) (d : p.natDegree = 1) : Stable p := by
  intro q e
  obtain ⟨t,w⟩ := e
  have z : p ≠ 0 := by intro h; simp [h] at d
  have l := z
  rw [w] at l
  rw [w,natDegree_mul (left_ne_zero_of_mul l) (right_ne_zero_of_mul l)] at d
  by_cases b : q.natDegree = 0
  · exact of_constant b
  exact remove_constant a z t w (by omega)

end

/-! A strictly positive real quadratic has no linear real divisor. The endpoint factors are one and the square of the mass variable. -/
section
open Polynomial
variable {p q : ℝ[X]}

theorem quadratic (a : Aligned p) (d : p.natDegree = 2)
    (b : ∀ x : ℝ, 0 < p.eval x) : Stable p := by
  intro q e
  obtain ⟨t,w⟩ := e
  have z : p ≠ 0 := by intro h; simp [h] at d
  have l := z
  rw [w] at l
  have v := left_ne_zero_of_mul l
  rw [w,natDegree_mul v (right_ne_zero_of_mul l)] at d
  by_cases e₀ : q.natDegree = 0
  · exact of_constant e₀
  have e₁ : q.natDegree ≠ 1 := by
    intro h
    obtain ⟨x,u⟩ := exists_root_of_degree_eq_one (show q.degree = 1 by
      rw [degree_eq_natDegree v,h]; rfl)
    have k := b x
    rw [w,eval_mul,show eval x q = 0 from u,zero_mul] at k
    exact (lt_irrefl _ k)
  exact remove_constant a z t w (by omega)

theorem variable_stable : Stable X := by
  refine linear ?_ natDegree_X
  intro j
  rw [eval_X,coeff_X]
  split <;> norm_num

theorem factor (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) :
    Stable (C x + C (1-x)*X^2) := by
  rcases a.eq_or_lt with z|z
  · rw [← z]
    simpa [pow_two] using stable_mul variable_stable variable_stable
  rcases b.eq_or_lt with v|v
  · rw [v]
    simpa using stable_one
  have t := sub_pos.mpr v
  apply quadratic
  · intro j
    rw [eval_add,eval_C,eval_mul,eval_C,eval_pow,eval_X,coeff_add,coeff_C_mul,
      coeff_C,coeff_X_pow]
    simp only [one_pow,mul_one,add_sub_cancel]
    split_ifs <;> nlinarith
  · rw [natDegree_add_eq_right_of_natDegree_lt,natDegree_C_mul t.ne',natDegree_X_pow]
    rw [natDegree_C,natDegree_C_mul t.ne',natDegree_X_pow]
    decide
  · intro y
    rw [eval_add,eval_C,eval_mul,eval_C,eval_pow,eval_X]
    positivity

end

/-! Use the value one in the existing charge orientation to fix all coefficient signs of the actual finite Pfaffian. -/
section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum D

include g lo even in
theorem positive (j : ℕ) : 0 ≤ (pf U).coeff j := by
  have h := stable_prod Finset.univ (fun i => C (d i) + C (1-d i)*X^2)
    (fun i => factor (d i) (ModeProduct.nonnegative D i)
      (ModeProduct.interval D (ModeProduct.dirac U) i))
  have z := h (pf U) (by rw [← fourth β U g even]; exact dvd_pow_self _ (by decide)) j
  rwa [at_one β U g lo even,one_mul] at z

include g even in
theorem degree :
    (pf U).natDegree ≤ Fintype.card (Slot n) / 2 := by
  have b : ((pf U)^4).natDegree ≤ Fintype.card (Slot n) * 2 := by
    rw [fourth β U g even]
    refine (natDegree_prod_le _ _).trans ?_
    rw [← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum (fun i _ => (natDegree_add_le _ _).trans (max_le ?_ ?_))
    · simp
    · refine (natDegree_mul_le).trans ?_
      simp
  rw [natDegree_pow] at b
  omega

end

end
end XuGap.MassPolynomial
#print axioms XuGap.MassPolynomial.Aligned
#print axioms XuGap.MassPolynomial.Stable
#print axioms XuGap.MassPolynomial.aligned_constant
#print axioms XuGap.MassPolynomial.aligned_mul
#print axioms XuGap.MassPolynomial.stable_mul
#print axioms XuGap.MassPolynomial.stable_one
#print axioms XuGap.MassPolynomial.stable_prod
#print axioms XuGap.MassPolynomial.of_constant
#print axioms XuGap.MassPolynomial.remove_constant
#print axioms XuGap.MassPolynomial.linear
#print axioms XuGap.MassPolynomial.quadratic
#print axioms XuGap.MassPolynomial.variable_stable
#print axioms XuGap.MassPolynomial.factor
#print axioms XuGap.MassPolynomial.positive
#print axioms XuGap.MassPolynomial.degree
