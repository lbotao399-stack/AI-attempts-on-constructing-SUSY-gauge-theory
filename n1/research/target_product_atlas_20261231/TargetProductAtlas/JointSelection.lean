import TargetProductAtlas.JointBudget
import TargetProductAtlas.OuterIntegral
import TargetProductAtlas.ModesAdd

/-! One cutoff refinement and one period subsequence work for every joint ordered test, with no preassigned target. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}



def JointPairings (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (g : ℕ → ℕ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (f : TestSpace (Sites k)), TimeOrdered f →
    HasPairing (latticeForm c N a β Z l) g f

theorem joint_outer (p : ProductEstimates c N a β Z) (B : BoundedProducts c N a β Z) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ JointPairings c N a β Z g := by
  obtain ⟨g,hg,H⟩ := compact_products B
  refine ⟨g,hg,fun k l f hf => ?_⟩
  obtain ⟨s,hs,hcov⟩ := patches hf.1 hf.2
  obtain ⟨b,hb,h1⟩ := join_patches s hs
  exact mode_pairing hg (built_limit hg H B l hb) (p.built l hb) (built_disk B l hb)
    (K := tsupport f) (fun y hy => h1 y (hcov y hy)) Subset.rfl

theorem common_selection (P : Path c N a β Z) (hs : CenteredRows N c)
    (B : MarkedOrders P) (h : EvenComparison P) :
    ∃ φ g : ℕ → ℕ, StrictMono φ ∧ StrictMono g ∧
      CutoffLimits c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      JointBudget c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      JointPairings c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) g := by
  obtain ⟨φ,hφ,hc,hb⟩ := selected_bounds P hs B h
  have hp : ProductEstimates c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) :=
    ((marked_orders_iff P hs).mp B).thin (φ := fun _ => φ) (fun _ => hφ)
  obtain ⟨g,hg,ht⟩ := joint_outer hp hb
  exact ⟨φ,g,hφ,hg,hc,joint_budget hp hb,ht⟩

end
end TargetReconstruction.UniformOrder
