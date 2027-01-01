import TargetScheduleSuffix.Spacing

/-! Registration of the two reference schedules. The hypotheses compare only explicit radii and one-loop centers, independently of all solutions. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n K : ℕ} (A : History n) (B : History (K+n))

structure Aligned (D μ b : ℝ) : Prop where
  base : B.x = A.x
  same : ∀ j < n, B.m (K+j) = A.m j
  loop : ‖extra K B - (μ : ℂ)‖ ≤ b
  large : 0 < A.x ∧ 60 ≤ scale A.x
  init : B.r 0 = radius A.x
  scales : ∃ v : ℕ → ℝ, v 0 = A.x ∧ Monotone v ∧
    ∀ j ≤ n, A.r j = radius (v j) ∧ B.r (K+j) = radius (v j + D)

variable {A B} {D μ b : ℝ}

theorem before (h : Aligned A B D μ b) : A.r 0 = radius A.x := by
  obtain ⟨v,k,_,s⟩ := h.scales
  rw [(s 0 (Nat.zero_le n)).1,k]

theorem total_front (h : Aligned A B D μ b) (d : 0 ≤ D) (k : D ≤ 4 * scale A.x ^ 30) :
    toll (n:=n) (K:=K) B ≤ 1 := by
  apply front_price
  obtain ⟨v,e,_,s⟩ := h.scales
  rw [h.init,show B.r K = radius (v 0 + D) from (s 0 (Nat.zero_le n)).2,e]
  exact radius_initial h.large.2 h.large.1 d k

theorem shared {w : ℝ} (h : Aligned A B D μ b) (d : 0 ≤ D) (u : 0 ≤ μ)
    (r : w + μ + b + D/4 ≤ radius A.x) : cover A B w := by
  apply common_cover A B h.base h.same h.loop u (D:=D) _ (by rw [before h];exact r)
  intro j hj
  obtain ⟨v,k,m,s⟩ := h.scales
  have a : A.x ≤ v j := k ▸ m (Nat.zero_le j)
  have q := radius_move_le (h.large.2.trans (scale_mono h.large.1 a))
    (h.large.1.trans_le a) d
  rw [h.init,before h,(s j hj).1,(s j hj).2]
  linarith

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.Aligned
#print axioms TargetScheduleSuffix.before
#print axioms TargetScheduleSuffix.total_front
#print axioms TargetScheduleSuffix.shared
