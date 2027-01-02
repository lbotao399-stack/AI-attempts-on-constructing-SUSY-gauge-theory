import MayerDerivatives.Share

/-! A derivative may fall on a single occurrence. Its bound retains a full square-root price and the unchanged exponent two in the endpoint envelope. -/
namespace XuGap.MayerDerivatives
noncomputable section
open scoped BigOperators

open WickJets (priced)
open KernelJets (expense expense_one exponential absolute no_constant)
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
  {n N : ℕ} {D x P : ℝ} {f : E → ℂ}

theorem grow (le : n ≤ N) : expense n Complex.exp 0 ≤ expense N Complex.exp 0 := by
  unfold expense
  refine add_le_add le_rfl (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le le)) ?_
    (by positivity) (by positivity))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => norm_nonneg _)

theorem tilt (le : n ≤ N) (hx : 0 ≤ x) (small : x ≤ 1) (hp : 0 ≤ P)
    (hd : 0 ≤ D) (hn : 1 ≤ n) :
    (expense n Complex.exp 0 * (D*(1+x*P)*x^(n:ℝ)⁻¹))^n * Real.exp (x^2*P) ≤
      (cost N*D)^n * (x*Real.exp (2*x*P)) := by
  have q := mul_le_mul_of_nonneg_right (pow_le_of_le_one hx small (by decide : 2 ≠ 0)) hp
  have b := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (expense_one _ _ _)) (grow le) n)
    (polynomial le (mul_nonneg hx hp)) (by positivity) (zero_le_one.trans (one_le_pow₀ (expense_one _ _ _)))
  have e := mul_le_mul_of_nonneg_right (mul_le_mul b (Real.exp_le_exp.mpr q) (Real.exp_nonneg _)
    (by unfold expense; positivity)) (mul_nonneg (pow_nonneg hd n) hx)
  rw [mul_pow,mul_pow _ (x^(n:ℝ)⁻¹),Real.rpow_inv_natCast_pow hx (by omega),
    mul_pow D,show 2*x*P = x*P+x*P by ring,Real.exp_add,cost,mul_pow,mul_pow]
  exact le_trans (le_of_eq (by ring)) (e.trans_eq (by ring))

theorem scalar (hx : 0 ≤ x) (small : x ≤ 1) (hp : 0 ≤ P) (hd : 0 ≤ D)
    (h : priced N u D (x^2*P) f) :
    priced N u (cost N*D) (x*Real.exp (2*x*P)) (fun w => Complex.exp (f w)-1) := by
  have d := Complex.contDiff_exp.comp h.1
  refine ⟨d.sub contDiff_const,fun n le => ?_⟩
  by_cases hz : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact KernelJets.excess hx small hp h.value
  have hn : 1 ≤ n := by omega
  have p : (n : WithTop ℕ∞) ≤ N := by exact_mod_cast le
  rw [no_constant (h := fun w => Complex.exp (f w)) d hn le]
  have v := exponential (by positivity : 0 ≤ D*(1+x*P)*x^(n:ℝ)⁻¹)
    (f := fun w => f w - f u) (u := u) ((h.1.sub (contDiff_const (c := f u))).of_le p)
    (sub_self _) (split hx small hp hd h hn le)
  simp_rw [Complex.exp_sub] at v
  have b := absolute (f := fun w => Complex.exp (f w)) (Complex.exp_ne_zero _) (d.of_le p)
    v (by unfold expense; positivity) n le_rfl
  exact b.trans ((mul_le_mul_of_nonneg_left
    ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr h.value))
    (by unfold expense; positivity)).trans (tilt le hx small hp hd hn))

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.grow
#print axioms XuGap.MayerDerivatives.tilt
#print axioms XuGap.MayerDerivatives.scalar
