import TargetScheduleSuffix.Prefix

/-! The prefix estimate and the growth of the two radius functions suffice for domain overlap. Neither estimate involves the fitted couplings. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n K : ℕ} (A : History n) (B : History (K+n))

theorem cover_of_growth {h a D : ℝ}
    (cent : ∀ s, ‖center B (up K s) - center A s‖ ≤ a)
    (grow : ∀ j ≤ n, B.r (K+j) - B.r 0 ≤ 4 * (A.r j - A.r 0) + D)
    (room : h + a + D / 4 ≤ A.r 0) : cover A B h := by
  intro j
  have k : cost B (up K j) ≤ (B.r (K+j.val) - B.r 0) / 4 :=
    B.price.step (up K j)
  linarith [cent j,grow j.val (by omega)]

theorem common_cover {h κ b D : ℝ}
    (base : B.x = A.x) (same : ∀ j < n, B.m (K+j) = A.m j)
    (loop : ‖extra K B - (κ : ℂ)‖ ≤ b) (pos : 0 ≤ κ)
    (near : ∀ j ≤ n, B.r (K+j) - B.r 0 ≤ A.r j - A.r 0 + D)
    (room : h + κ + b + D / 4 ≤ A.r 0) : cover A B h := by
  refine cover_of_growth A B (a:=κ+b) ?_ (D:=D) ?_ (by linarith)
  · intro s
    rw [displaced A B base same]
    have e := norm_add_le (extra K B - (κ : ℂ)) (κ : ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos] at e
    linarith
  · intro j hj
    linarith [near j hj,A.price.mono 0 j (Nat.zero_le _)]

theorem front_price (small : B.r K ≤ B.r 0 + 4) : toll (n:=n) (K:=K) B ≤ 1 := by
  have e : toll (n:=n) (K:=K) B ≤ (B.r K - B.r 0) / 4 :=
    B.price.step (up K (0 : Fin (n+1)))
  linarith

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.cover_of_growth
#print axioms TargetScheduleSuffix.common_cover
#print axioms TargetScheduleSuffix.front_price
