import TargetProductAtlas.RowsNear
import TargetProductAtlas.Experiment

/-! Diagonal compactness at the second limit with one increasing sequence for all arities and label words. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}



def capturedCaps (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (g : ℕ → ℕ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (p : RegionCode k) (i : SlotTable k),
    CauchySeq (fun n => capReading (latticeForm c N a β Z l) (g n) (sample p i))

theorem extract_caps (h : BoundedProducts c N a β Z) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ capturedCaps c N a β Z g := by
  let x (m : ℕ) (r : ReadingIndex) :=
    capReading (latticeForm c N a β Z r.2.1) m (sample r.2.2.1 r.2.2.2)
  obtain ⟨g,hg,H⟩ := extract x
  exact ⟨g,hg,fun k l p i => H ⟨k,l,p,i⟩
    (bounded_caps (h k l _ p.property) (sample_in p i))⟩

end
end TargetReconstruction.UniformOrder
