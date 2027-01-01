import TargetProductAtlas.CAPAverage
import TargetProductAtlas.CapsWeight

/-! Convergence of the limiting symbol on a family of products and its value at zero. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {b u v : TestSpace (Sites k)} {K : Set (Sites k)} {g : ℕ → ℕ}

def ModeLimit (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (g : ℕ → ℕ) (l : Fin k → Paper.Field) (b : TestSpace (Sites k)) : Prop :=
  ∀ ξ : Frequency k, ∃ z : ℂ, Tendsto (fun m =>
    capLimit (fun n => response c N a β Z l (g m) n b ξ)) atTop (𝓝 z)

theorem atom_limit (H : AllCaps c N a β Z g) (l : Fin k → Paper.Field)
    {u : Factors k} (hu : Cuts u) : ModeLimit c N a β Z g l (Boundary.tensor u) := by
  obtain ⟨D,h,hi⟩ := hu
  intro ξ
  simp only [response_tensor h hi]
  exact H k l (modulated h hi ξ) ⟨D,h,modulated_box h hi ξ⟩

theorem empty_mode : ModeLimit c N a β Z g l 0 := by
  intro ξ
  simp only [response,latticeCorrelation,zero_apply,zero_mul,mul_zero,Finset.sum_const_zero]
  exact ⟨_,tendsto_const_nhds⟩

end
end TargetReconstruction.UniformOrder
