import ProtectedIntegral.Price

/-! Keep one full amplitude on every differentiated exponential. The positive-order argument follows KernelJets.Mark with one power of x, including x equal to zero. -/
namespace XuGap.ProtectedIntegral
noncomputable section
open scoped BigOperators

open FrozenLog (square square_scale)
open InteriorJets (fixed fixed_smooth)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {c d t D B : ℝ} {v : Fin 3 → ℝ} {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {f : E → Fin 3 → ℝ} {F : E → ℂ}

open KernelJets (expense no_constant exponential absolute)
variable {x T : ℝ} (hx : 0 ≤ x) (small : x ≤ 1)
    (ht : 1 ≤ T) (hd : 0 ≤ D) (df : ContDiff ℝ N F)
    (bound : ∀ k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k F u‖ ≤ D^k * (x*T))

include hx small ht hd bound df in
theorem marked {n : ℕ} (hn : 1 ≤ n) (le : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun w => Complex.exp (F w)) u‖ ≤
      (expense N Complex.exp 0 * D*T)^n * (x * Real.exp ‖F u‖) := by
  let r := x ^ (n:ℝ)⁻¹
  have hr : 0 ≤ r := Real.rpow_nonneg hx _
  have eq : r^n = x := Real.rpow_inv_natCast_pow hx (by omega)
  have tl := zero_le_one.trans ht
  have dh := df.sub (contDiff_const (c := F u))
  have bd (i : ℕ) (hi : 1 ≤ i) (he : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun w => F w - F u) u‖ ≤ (D*T*r)^i := by
    rw [no_constant df hi (he.trans le),mul_pow,mul_pow,mul_assoc]
    refine (bound i hi (he.trans le)).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd _))
    rw [mul_comm]
    have h₁ := pow_le_pow_of_le_one hr (Real.rpow_le_one hx small (by positivity)) he
    rw [eq] at h₁
    exact mul_le_mul (by simpa only [pow_one] using pow_le_pow_right₀ ht hi)
      h₁ hx
      (pow_nonneg tl _)
  have step := exponential (by positivity : 0 ≤ D*T*r)
    (f := fun w => F w - F u) (u := u)
    (dh.of_le (show (n : WithTop ℕ∞) ≤ N by exact_mod_cast le)) (sub_self _) bd
  have h₀ : expense n Complex.exp 0 ≤ expense N Complex.exp 0 := by
    unfold expense
    refine add_le_add le_rfl (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le le)) ?_
      (by positivity) (by positivity))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => norm_nonneg _)
  simp_rw [Complex.exp_sub] at step
  have d := Complex.contDiff_exp.comp df
  have t := absolute (f := fun w => Complex.exp (F w)) (Complex.exp_ne_zero _) (d.of_le
    (show (n : WithTop ℕ∞) ≤ N by exact_mod_cast le))
    step (by unfold expense; positivity) n le_rfl
  rw [show expense n Complex.exp 0 * (D*T*r) = (expense n Complex.exp 0 * D*T)*r by ring,
    mul_pow _ r,eq,mul_assoc] at t
  exact t.trans (mul_le_mul (pow_le_pow_left₀ (by unfold expense; positivity)
    (by gcongr) n) (mul_le_mul_of_nonneg_left (Complex.norm_exp_le_exp_norm _) hx)
    (by positivity) (by unfold expense; positivity))

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.marked
