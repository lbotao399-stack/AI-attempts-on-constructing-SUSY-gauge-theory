import XuGap.FourGenerators
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
open Filter
noncomputable section
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem actualCLMCauchy (u : ℕ → H →L[ℂ] H)
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → ‖u n-u m‖ < ε) : CauchySeq u := by
  refine (Metric.cauchySeq_iff (u := u)).2 ?_
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  exact ⟨N,fun n hn m hm => by rw [dist_eq_norm]; exact hN n m hn hm⟩
#print axioms XuGap.actualCLMCauchy
end XuGap
