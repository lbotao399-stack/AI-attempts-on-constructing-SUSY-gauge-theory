import TargetProductAtlas.RowsNear
import TargetProductAtlas.Experiment

/-! Form a table of the outer limits of the actual inner readings. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}


variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

variable {D : Box k} {P : Path c N a β Z}

def TableLimit (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (p : RegionCode k) (i : SlotTable k),
    Tendsto (fun m => capReading (latticeForm c N a β Z l) m (sample p i)) atTop
      (𝓝 (target G j l (Boundary.tensor (sample p i))))

theorem ProductLimits.samples (h : ProductLimits G j c N a β Z) :
    TableLimit G j c N a β Z :=
  fun k l p i => (h k l _ (sample_cuts p i)).cap

def MarkedTable (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V) (P : Path c N a β Z) : Prop :=
  ∀ k, 2 ≤ k → ∀ l : Fin k → Paper.Field, wordSign l = 1 →
    ∀ (p : RegionCode k) (i : SlotTable k),
      RawError P l (sample p i) (target G j l (Boundary.tensor (sample p i)))

theorem MarkedErrors.samples (h : MarkedErrors G j P) : MarkedTable G j P :=
  fun k hk l hw p i => h k hk l hw _ (sample_cuts p i)

end
end TargetReconstruction.UniformOrder
