import ActualOldNativeDetHalfShellSummable432
import Mathlib.Tactic
/-! Full countable determinant depth price after charging every actual
cover center. The existing mandatory rare coefficient is kept outside
the geometric reserve; no replacement by a unit prefactor. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeDetCoverGeometric432(f:ℕ→ℝ)(C δ α:ℝ)(K:ℕ)
    (hC:0≤C)(hδ:0≤δ)(hα:0≤α)(hSmall:δ*Real.exp α≤1/2)
    (hf:∀k,0≤f k)(hPrice:∀k,f k≤C*δ^k*Real.exp (α*((k:ℝ)+K))):
    Summable f ∧ (∑'k:ℕ,f k)≤2*C*Real.exp (α*K):=by
  have hp(k:ℕ):f k≤(C*Real.exp (α*K))*(δ*Real.exp α)^k:=by
    refine (hPrice k).trans_eq ?_
    rw [mul_add,Real.exp_add,mul_comm α (k:ℝ),Real.exp_nat_mul,mul_pow]
    ring
  have h:=actualOldNativeDetHalfShellSummable432 f (C*Real.exp (α*K)) (δ*Real.exp α)
    (by positivity) (by positivity) hSmall hf hp
  exact ⟨h.1,h.2.trans_eq (by ring)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetCoverGeometric432
