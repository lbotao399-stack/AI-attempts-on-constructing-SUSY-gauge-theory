import TargetProductAtlas.BuiltDisk
import TargetProductAtlas.CapIntegral

/-! Derive the joint distribution bound on the full array before any choice of outer subsequence. -/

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

def JointBudget (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)), IsCompact K → K ⊆ ordered k →
    UniformBound (latticeForm c N a β Z l) K

theorem joint_budget (p : ProductEstimates c N a β Z) (B : BoundedProducts c N a β Z) :
    JointBudget c N a β Z := by
  intro k l K hK hO
  obtain ⟨s,hs,hcov⟩ := patches hK hO
  obtain ⟨b,hb,h1⟩ := join_patches s hs
  have hw : ∀ y ∈ K, b y = 1 := fun y hy => h1 y (hcov y hy)
  have hD := built_disk B l hb
  have hR := p.built l hb
  refine uniform hK ?_ ((product_order_iff.mp p) k l K hK hO)
  intro f hf
  obtain ⟨L,hL⟩ := integral_bounded hD f
  refine ⟨L+1,?_⟩
  filter_upwards [before_limit hR hD hw hf,hL] with m hm hl
  exact (hm.2.norm.eventually (gt_mem_nhds (hl.trans_lt (lt_add_one L)))).mono
    fun _ hn => le_of_lt hn

end
end TargetReconstruction.UniformOrder
