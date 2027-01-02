import TargetThinRows.Local
import TargetThinRows.Anchor

/-! The whole tail costs at most twice the incoming price. The first step of the tail supplies the additional small factor. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain.Rates
variable {t : Chain E A} (r : t.Rates)

theorem next (s : ℕ) (x : A (s+1)) : t.price s (t.step s (t.rem (s+1) x)) ≤
    r.b s * t.price (s+1) x :=
  (r.drop s _ (t.vanishes _ _)).trans
    (mul_le_mul_of_nonneg_left (le_max_right ..) (r.bpos s))

theorem increase (s : ℕ) (x : A (s+1))
    (h : ‖t.effective s (t.step s (t.rem (s+1) x))‖ ≤
      2 * t.price s (t.step s (t.rem (s+1) x))) :
    ‖t.effective (s+1) x - t.read (s+1) x‖ ≤
      (2 * (r.a s * r.b s)) * t.price (s+1) x := by
  rw [correction]
  refine (r.lift s _).trans ((mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (r.next s x) (by norm_num))) (r.apos s)).trans_eq ?_)
  ring

include r in
theorem stable (s : ℕ) (x : A s) : ‖t.effective s x‖ ≤ 2 * t.price s x := by
  induction s with
  | zero =>
    rw [effective]
    exact (le_max_left ..).trans (le_mul_of_one_le_left (t.price_nonneg 0 x) (by norm_num))
  | succ s ih =>
    have h := r.increase s x (ih _)
    have h₁ : 2 * (r.a s * r.b s) ≤ 1 := by linarith only [r.gap s]
    have h₂ := h.trans (mul_le_of_le_one_left (t.price_nonneg _ _) h₁)
    rw [two_mul]
    exact (norm_le_norm_sub_add _ (t.read (s+1) x)).trans
      (add_le_add h₂ (le_max_left ..))

theorem comparison (s : ℕ) (x : A (s+1)) :
    ‖t.read (s+1) x - t.effective (s+1) x‖ ≤
      2 * (r.a s * r.b s) * t.price (s+1) x := by
  rw [norm_sub_rev]
  exact r.increase s x (r.stable s _)

end Chain.Rates

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Rates.next
#print axioms TargetThinRows.Chain.Rates.increase
#print axioms TargetThinRows.Chain.Rates.stable
#print axioms TargetThinRows.Chain.Rates.comparison
