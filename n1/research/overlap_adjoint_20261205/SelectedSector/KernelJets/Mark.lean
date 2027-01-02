import KernelJets.Excess
import KernelJets.Segment

/-! For order n spend the nth root of x in each direction of the composition estimate. The final derivative retains x even when there is only one marked exponent. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {x T P : ℝ} (hx : 0 ≤ x) (small : x ≤ 1)
    (ht : 1 ≤ T) (hd : 0 ≤ D) {f : E → ℂ} (df : ContDiff ℝ K f)
    (bound : ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k f u‖ ≤ D^k * (x^2*T))

theorem no_constant {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} (dh : ContDiff ℝ K h) {i : ℕ} (hi : 1 ≤ i) (le : i ≤ K) (b : F) :
    iteratedFDeriv ℝ i (fun w => h w-b) u = iteratedFDeriv ℝ i h u := by
  have hn : (i : WithTop ℕ∞) ≤ K := by exact_mod_cast le
  change iteratedFDeriv ℝ i (h - fun _ => b) u = _
  rw [iteratedFDeriv_sub_apply (dh.of_le hn).contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : i ≠ 0),Pi.zero_apply,sub_zero]

include hx small ht hd bound df in
theorem marked_exp {n : ℕ} (hn : 1 ≤ n) (le : n ≤ K) :
    ‖iteratedFDeriv ℝ n (fun w => Complex.exp (f w)) u‖ ≤
      (expense K Complex.exp 0 * D*T)^n * (x * Real.exp ‖f u‖) := by
  let r := x ^ (n:ℝ)⁻¹
  have hr : 0 ≤ r := Real.rpow_nonneg hx _
  have eq : r^n = x := Real.rpow_inv_natCast_pow hx (by omega)
  have tl := zero_le_one.trans ht
  have dh := df.sub (contDiff_const (c := f u))
  have bd (i : ℕ) (hi : 1 ≤ i) (he : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun w => f w - f u) u‖ ≤ (D*T*r)^i := by
    rw [no_constant df hi (he.trans le),mul_pow,mul_pow,mul_assoc]
    refine (bound i hi (he.trans le)).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd _))
    rw [mul_comm]
    have h₁ := pow_le_pow_of_le_one hr (Real.rpow_le_one hx small (by positivity)) he
    rw [eq] at h₁
    exact mul_le_mul (by simpa only [pow_one] using pow_le_pow_right₀ ht hi)
      ((pow_le_of_le_one hx small (by decide : 2 ≠ 0)).trans h₁) (sq_nonneg _)
      (pow_nonneg tl _)
  have step := exponential (by positivity : 0 ≤ D*T*r)
    (f := fun w => f w - f u) (u := u)
    (dh.of_le (show (n : WithTop ℕ∞) ≤ K by exact_mod_cast le)) (sub_self _) bd
  have h₀ : expense n Complex.exp 0 ≤ expense K Complex.exp 0 := by
    unfold expense
    refine add_le_add le_rfl (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le le)) ?_
      (by positivity) (by positivity))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => norm_nonneg _)
  simp_rw [Complex.exp_sub] at step
  have d := Complex.contDiff_exp.comp df
  have t := absolute (f := fun w => Complex.exp (f w)) (Complex.exp_ne_zero _) (d.of_le
    (show (n : WithTop ℕ∞) ≤ K by exact_mod_cast le))
    step (by unfold expense; positivity) n le_rfl
  rw [show expense n Complex.exp 0 * (D*T*r) = (expense n Complex.exp 0 * D*T)*r by ring,
    mul_pow _ r,eq,mul_assoc] at t
  exact t.trans (mul_le_mul (pow_le_pow_left₀ (by unfold expense; positivity)
    (by gcongr) n) (mul_le_mul_of_nonneg_left (Complex.norm_exp_le_exp_norm _) hx)
    (by positivity) (by unfold expense; positivity))

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.no_constant
#print axioms XuGap.KernelJets.marked_exp
