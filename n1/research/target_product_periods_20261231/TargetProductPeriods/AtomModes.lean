import TargetProductPeriods.ReadTensor
import TargetProductPeriods.Modes
import TargetProductPeriods.OuterGrowth

/-! Products give both frequency estimates for the same array of regulators. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def TestModes (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (l : Fin k → Paper.Field) (b : TestSpace (Sites k)) : Prop :=
  TimeOrdered b ∧ Modes (fun m n => response c N a β Z l m n b) (answer G j l b)

theorem atom_modes (P : ProductLimits G j c N a β Z) (H : ProductEstimates c N a β Z)
    {b : Factors k} (hb : Cuts b) : TestModes G j c N a β Z l (Boundary.tensor b) := by
  refine ⟨hb.time,?_⟩
  obtain ⟨D,h,hb⟩ := hb
  have hl (u) (hu : InBox u D) := P k l u ⟨D,h,hu⟩
  have ho := H k l D h
  have e : (fun m n => response c N a β Z l m n (Boundary.tensor b)) =
      fun m n ξ => rowSamples (latticeForm c N a β Z l) m (modulated h hb ξ) n :=
    funext fun m => funext fun n => funext (response_tensor h hb m n)
  rw [e]
  refine ⟨fun ξ => ?_,
    outer_growth h (fun u hu => ⟨_,hl u hu⟩) ho _ (modulated_box h hb) (modulated_growth h hb),
    row_growth h ho _ (modulated_box h hb) (modulated_growth h hb)⟩
  rw [answer_tensor h hb]
  exact (hl _ (modulated_box h hb ξ)).cap

end
end TargetReconstruction.UniformOrder
