import TargetProductPeriods.SmallOrders
import TargetProductPeriods.RawEquivalence

/-! Recover the omitted words by the vacuum identity, the spin action and exact one-point centering. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

variable {D : Box k} {u : Factors k} {P : Path c N a β Z}

theorem MarkedErrors.close (h : MarkedErrors G j P) (hs : CenteredRows N c)
    (E : Euclidean o G) (H : TargetLabels o o' j) (h₀ : CenteredPoints G j) :
    ProductClose G j c N a β Z := by
  intro k l u hu
  by_cases hw : wordSign l = 1
  · rcases k with _ | (_ | k)
    · rw [empty_target E]
      exact error_of_exact P hu _ (Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        empty_word _ P.cutoff _ _)
    · rw [scalar_center E h₀ l hw u]
      exact error_of_exact P hu _ (hs.mono fun _ hm => hm.mono fun _ hn =>
        physical_single _ P.cutoff hn _ _)
    exact (raw_error_iff P hu).mp (h _ (by omega) l hw u hu)
  rw [odd_target E H hw hu.time]
  exact error_of_exact P hu _ (Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    odd_physical _ c l hw _)

theorem ProductClose.errors (h : ProductClose G j c N a β Z) (P : Path c N a β Z) :
    MarkedErrors G j P :=
  fun k _ l _ u hu => (raw_error_iff P hu).mpr (h k l u hu)

end
end TargetReconstruction.UniformOrder
