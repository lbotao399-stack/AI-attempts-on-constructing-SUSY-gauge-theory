import TargetThinRows.Estimate

/-! The estimate at any intermediate level only uses the diagonal column price on that level. Products use precisely the intervening steps. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain.Rates
variable {t : Chain E A} (r : t.Rates)

theorem error_le (s : ℕ) (x : A s) :
    ‖t.error s x‖ ≤ (1 + r.d s) * t.price s x := by
  have g : ‖t.rem s x‖ ≤ t.price s x := le_max_right ..
  have e : t.error s x = t.rem s x - t.column s (t.effective s x - t.read s x) := by
    rw [rem,error,map_sub]
    abel
  have h : ‖t.effective s x - t.read s x‖ ≤ 1 * t.price s x := by
    cases s with
    | zero => rw [effective,sub_self,norm_zero];exact mul_nonneg (by norm_num) (t.price_nonneg _ _)
    | succ s =>
      rw [norm_sub_rev]
      exact (r.comparison s x).trans
        (mul_le_mul_of_nonneg_right (by linarith only [r.gap s]) (t.price_nonneg _ _))
  rw [e]
  refine (norm_sub_le ..).trans ((add_le_add g ((r.stencil s _).trans
    (mul_le_mul_of_nonneg_left h (r.dpos s)))).trans_eq ?_)
  ring

theorem to_level (s k : ℕ) (x : A (s+k)) :
    ‖t.down s k (t.error (s+k) x)‖ ≤
      (1 + r.d s) * (∏ i ∈ Finset.range k, r.b (s+i)) * t.price (s+k) x := by
  induction k with
  | zero => simpa [down] using r.error_le s x
  | succ k ih =>
    change ‖t.down s k (t.step (s+k) (t.error (s+k+1) x))‖ ≤ _
    rw [descend_error, Finset.prod_range_succ]
    have h : 0 ≤ (1 + r.d s) * (∏ i ∈ Finset.range k, r.b (s+i)) :=
      mul_nonneg (by have := r.dpos s; positivity)
        (Finset.prod_nonneg fun _ _ => r.bpos _)
    refine (ih _).trans ((mul_le_mul_of_nonneg_left (r.next (s+k) x) h).trans_eq ?_)
    ring!

theorem raise_norm (s k : ℕ) :
    ‖(t.ascend (s+k)).toContinuousLinearMap‖ ≤
      ‖(t.ascend s).toContinuousLinearMap‖ * (∏ i ∈ Finset.range k, r.a (s+i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    apply ContinuousLinearMap.opNorm_le_bound
    · exact mul_nonneg (norm_nonneg _) (mul_nonneg
        (Finset.prod_nonneg fun _ _ => r.apos _) (r.apos _))
    intro v
    have e := ((t.ascend (s+k)).toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    refine (r.lift (s+k) (t.ascend (s+k) v)).trans
      ((mul_le_mul_of_nonneg_left e (r.apos _)).trans_eq ?_)
    ring!

end Chain.Rates

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Rates.error_le
#print axioms TargetThinRows.Chain.Rates.to_level
#print axioms TargetThinRows.Chain.Rates.raise_norm
