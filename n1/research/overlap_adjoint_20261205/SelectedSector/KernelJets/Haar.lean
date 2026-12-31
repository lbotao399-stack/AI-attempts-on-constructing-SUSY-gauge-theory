import KernelJets.Centered
import KernelJets.Budget

/-! Normalize each inverse Haar factor by its central value before taking the product. Only differentiated factors cost an inverse chart lower bound. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}

theorem real_product {J : Type} (f : J → E → ℝ) (s : Finset J)
    (h : ∀ i ∈ s, priced K u D 1 (f i)) :
    priced K u (s.card*D) 1 (fun w => ∏ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant K u (1 : ℝ)
  | @insert i s hi ih =>
    have step := multiply (h i (Finset.mem_insert_self _ _))
      (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)))
    simp only [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      Finset.prod_insert hi,add_mul,one_mul]
    rw [add_comm]
    rwa [one_mul] at step

variable (u : E)
variable {J : Type} [Fintype J] (j : J → E → ℝ) {c H C : ℝ}
    (hc : 0 < c) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (positive : ∀ i a, 0 < j i a)
    (protect : ∀ i, c ≤ j i u) (jac : ∀ i, priced K u H C (j i))

def jacRate (n K : ℕ) (c H C : ℝ) :=
  n * (expense K (fun t : ℝ => t⁻¹) 1 * (H*(1+C*c⁻¹)))

theorem jacRate_nn {n : ℕ} (hc : 0 < c) (hH : 0 ≤ H) (hC : 0 ≤ C) :
    0 ≤ jacRate n K c H C := by unfold jacRate expense; positivity

include hc hH hC positive protect jac in
omit [Fintype J] in
theorem direct (i : J) :
    priced K u (H*(1+C*c⁻¹)) 1 (fun w => j i w / j i u) := by
  have z := multiply (jac i) (constant K u (j i u)⁻¹)
  rw [add_zero,norm_inv,Real.norm_eq_abs,abs_of_pos (positive i u)] at z
  simp only [div_eq_mul_inv]
  refine ⟨z.1,fun k hk => ?_⟩
  by_cases zero : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero,mul_inv_cancel₀ (positive i u).ne',norm_one,pow_zero,one_mul]
  refine (z.2 k hk).trans ?_
  rw [mul_one,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH _)
  have le : (j i u)⁻¹ ≤ c⁻¹ := by simpa using one_div_le_one_div_of_le hc (protect i)
  exact (mul_le_mul_of_nonneg_left le hC).trans (positive_power (by positivity) (by omega))

include hc hH hC positive protect jac in
theorem haar :
    priced K u (jacRate (Fintype.card J) K c H C) 1 (fun w => ∏ i, j i u / j i w) := by
  unfold jacRate
  rw [← Finset.card_univ]
  refine real_product (fun i w => j i u / j i w) _ ?_
  intro i _
  have v := reciprocal (by positivity) (direct u j hc hH hC positive protect jac i)
    (div_self (positive i u).ne') (fun w => div_pos (positive i w) (positive i u))
  simpa only [inv_div] using v

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.real_product
#print axioms XuGap.KernelJets.jacRate
#print axioms XuGap.KernelJets.jacRate_nn
#print axioms XuGap.KernelJets.direct
#print axioms XuGap.KernelJets.haar
