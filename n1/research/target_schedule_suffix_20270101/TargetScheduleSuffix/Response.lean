import TargetScheduleSuffix.Trajectory

/-! The complex response and the real secants, on the closed disk of limits.md (2.1)–(2.2). Only the local return on its original box is used. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n : ℕ} (A : History n)

theorem real_fit {x : ℝ} (hx : domain A x) (s : Fin (n+1)) :
    (fit A x s).im = 0 := by
  have h := fitted A hx
  have hb := Paper.Step13ConjugateFit.conjugate_box _ _ _ A.localStep.realCenter h.1
  have e := alone A hx hb (by
    exact (Paper.Step13DependentPhysicalFit.phi_real_on_box A.localStep x A.price.pos
      (by simp) _ h.1).trans (congrArg _ h.2))
  have w := congrArg Complex.im (congrFun e s)
  change -(fit A x s).im = (fit A x s).im at w
  linarith

theorem response {x y : ℂ} (hx : domain A x) (hy : domain A y) :
    ‖fit A y - fit A x - (fun _ => y-x)‖ ≤ ‖y-x‖ / 399 := by
  let b := fun _ : Fin (n+1) => y-x
  have add : phi (center A) x (discrepancy A.R A.m) (fit A y) =
      fit A y - b := by
    funext s
    have e := congrFun (fitted A hy).2 s
    change _ = fit A y s - (y-x)
    conv_rhs => lhs; rw [← e]
    simp only [phi]
    abel
  have e := actual_lip A.localStep A.price x _ (fitted A hy).1 _ (fitted A hx).1
  change ‖phi (center A) x _ _ - phi (center A) x _ _‖ ≤ _ at e
  rw [add,(fitted A hx).2,sub_right_comm] at e
  have d : ‖b‖ ≤ ‖y-x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  have k := norm_add_le (fit A y - fit A x - b) b
  rw [sub_add_cancel] at k
  change ‖fit A y - fit A x - b‖ ≤ _
  linarith

theorem secant {x y : ℝ} (hx : domain A x) (hy : domain A y)
    (h : x ≤ y) (s : Fin (n+1)) :
    398 / 399 * (y - x) ≤ (fit A y s).re - (fit A x s).re ∧
    (fit A y s).re - (fit A x s).re ≤ 400 / 399 * (y - x) := by
  have r := response A hx hy
  have b : |(fit A y s - fit A x s - ((y : ℂ) - x)).re| ≤ ‖(y : ℂ) - x‖ / 399 :=
    (Complex.abs_re_le_norm _).trans
      (((pi_norm_le_iff_of_nonneg (by positivity)).mp r) s)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),
    Complex.sub_re,Complex.sub_re,Complex.ofReal_re] at b
  constructor <;> linarith [abs_le.mp b]

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.real_fit
#print axioms TargetScheduleSuffix.response
#print axioms TargetScheduleSuffix.secant
