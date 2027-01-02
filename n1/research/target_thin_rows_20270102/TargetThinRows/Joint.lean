import TargetThinRows.Propagate

/-! The coefficient expansion and the propagated remainder are controlled together. No separate growth assumption is imposed on the cumulative change of coordinates. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain.Rates
variable {t : Chain E A} (r : t.Rates)

def ratio (i : ℕ) : ℝ := r.a i * r.b i

def fixed (s : ℕ) : ℝ := ‖(t.ascend s).toContinuousLinearMap‖ * (1 + r.d s)

theorem ratio_pos (i : ℕ) : 0 ≤ r.ratio i := mul_nonneg (r.apos _) (r.bpos _)

theorem fixed_pos (s : ℕ) : 0 ≤ r.fixed s :=
  mul_nonneg (norm_nonneg _) (add_nonneg zero_le_one (r.dpos _))

theorem joint (s k : ℕ) (x : A (s+k)) :
    ‖(t.ascend (s+k)).toContinuousLinearMap‖ * ‖t.down s k (t.error (s+k) x)‖ ≤
      r.fixed s * ((∏ i ∈ Finset.range k, r.ratio (s+i)) * t.price (s+k) x) := by
  refine (mul_le_mul (r.raise_norm s k) (r.to_level s k x)
    (norm_nonneg _) ((norm_nonneg _).trans (r.raise_norm s k))).trans_eq ?_
  simp only [ratio, Finset.prod_mul_distrib, fixed]
  ring

end Chain.Rates

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Rates.ratio
#print axioms TargetThinRows.Chain.Rates.fixed
#print axioms TargetThinRows.Chain.Rates.ratio_pos
#print axioms TargetThinRows.Chain.Rates.fixed_pos
#print axioms TargetThinRows.Chain.Rates.joint
