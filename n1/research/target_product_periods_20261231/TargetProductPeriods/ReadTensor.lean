import TargetProductPeriods.DoubleData

/-! Factor the original response of the array at each frequency. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {D : Box k} {b : Factors k}

theorem response_tensor (h : Separated D) (hb : InBox b D) (m n : ℕ) (ξ : Frequency k) :
    response c N a β Z l m n (Boundary.tensor b) ξ =
      rowSamples (latticeForm c N a β Z l) m (modulated h hb ξ) n := by
  change _ = latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l
    (Boundary.tensor (modulated h hb ξ))
  have he : (Boundary.tensor (modulated h hb ξ) : Sites k → ℂ) =
      fun y => Boundary.tensor b y * wave ((chart (Sites k)).symm y) ξ :=
    funext (modulated_eq h hb ξ)
  rw [he]
  rfl

theorem response_sub {u v : TestSpace (Sites k)} (m n : ℕ) (ξ : Frequency k) :
    response c N a β Z l m n (u-v : TestSpace (Sites k)) ξ =
      response c N a β Z l m n u ξ - response c N a β Z l m n v ξ := by
  unfold response latticeCorrelation
  simp only [sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]

end
end TargetReconstruction.UniformOrder
