import TargetThinRows.Splitting

/-! One step acts only on a zero reading. All constants apply to the same source and the same linear step. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain
variable (t : Chain E A)

structure Rates where
  a : ℕ → ℝ
  b : ℕ → ℝ
  d : ℕ → ℝ
  apos : ∀ s, 0 ≤ a s
  bpos : ∀ s, 0 ≤ b s
  dpos : ∀ s, 0 ≤ d s
  lift : ∀ s v, ‖t.up s v‖ ≤ a s * ‖v‖
  stencil : ∀ s v, ‖t.column s v‖ ≤ d s * ‖v‖
  drop : ∀ s x, t.read (s+1) x = 0 → t.price s (t.step s x) ≤ b s * ‖x‖
  gap : ∀ s, a s * b s ≤ 1/2

theorem project_price (s : ℕ) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (r : ∀ x, ‖t.read s x‖ ≤ p * ‖x‖)
    (u : ∀ v, ‖t.column s v‖ ≤ d * ‖v‖) (x : A s) :
    t.price s x ≤ (1 + p + d*p) * ‖x‖ := by
  have hx := norm_nonneg x
  have z := mul_nonneg (mul_nonneg hd hp) hx
  have w := mul_nonneg hp hx
  refine max_le ((r x).trans ?_) ?_
  · linarith only [hx,z]
  · refine (norm_sub_le ..).trans (add_le_add le_rfl ((u _).trans
      (mul_le_mul_of_nonneg_left (r x) hd)) |>.trans ?_)
    linarith only [w]

theorem one_step (s : ℕ) {p d b : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (r : ∀ x, ‖t.read s x‖ ≤ p * ‖x‖)
    (u : ∀ v, ‖t.column s v‖ ≤ d * ‖v‖)
    (small : ∀ x, t.read (s+1) x = 0 → ‖t.step s x‖ ≤ b * ‖x‖)
    (x : A (s+1)) (h : t.read (s+1) x = 0) :
    t.price s (t.step s x) ≤ ((1 + p + d*p)*b) * ‖x‖ := by
  rw [mul_assoc]
  exact (t.project_price s hp hd r u _).trans
    (mul_le_mul_of_nonneg_left (small x h) (by positivity))

end Chain

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Rates
#print axioms TargetThinRows.Chain.project_price
#print axioms TargetThinRows.Chain.one_step
