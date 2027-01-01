import TargetProductAtlas.CapCauchy

/-! Extract one common outer subsequence for all products without a preassigned continuum candidate. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}


variable {g : ℕ → ℕ}

def AllCaps (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (g : ℕ → ℕ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (u : Factors k), Cuts u →
    ∃ z : ℂ, Tendsto (fun n => capReading (latticeForm c N a β Z l) (g n) u) atTop (𝓝 z)

theorem capturedCaps.all (h : capturedCaps c N a β Z g) (hg : StrictMono g)
    (B : BoundedProducts c N a β Z) :
    AllCaps c N a β Z g := by
  intro k l u hu
  obtain ⟨p,hp⟩ := covers_factor hu
  exact cauchySeq_tendsto_of_complete (h.box hg B l p (fun i => ⟨u i,hp i⟩))

theorem compact_products (B : BoundedProducts c N a β Z) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ AllCaps c N a β Z g := by
  obtain ⟨g,hg,h⟩ := extract_caps B
  exact ⟨g,hg,h.all hg B⟩

end
end TargetReconstruction.UniformOrder
