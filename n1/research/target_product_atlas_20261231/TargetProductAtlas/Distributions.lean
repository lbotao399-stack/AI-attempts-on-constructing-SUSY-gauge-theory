import TargetProductAtlas.Regularity
import TargetProductAtlas.DistributionData

/-! Recover a common family of compactly supported test functionals without assuming a continuum candidate. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}


variable {K : Set (Sites k)} {g : ℕ → ℕ}

theorem distributions_of_joint (hg : StrictMono g) (B : JointBudget c N a β Z)
    (h : JointPairings c N a β Z g) : CompactDistributions c N a β Z g := by
  intro k l K hK hO
  have hp : ∀ f ∈ testsOn K, HasPairing (latticeForm c N a β Z l) g f :=
    fun f hf => h k l f (timeOrdered_of_subset hK hO hf)
  let T : supportModule K →L[ℂ] ℂ :=
    ⟨localPairing _ _ hg hp,continuous_pairing hg hp (B k l K hK hO)⟩
  refine ⟨T,fun f => ?_⟩
  have hf := hp _ f.property
  exact ⟨rfl,innerValue _ f.val,hf.inner,hf.outer hg⟩

theorem select_distributions (P : Path c N a β Z) (hs : CenteredRows N c)
    (B : MarkedOrders P) (h : EvenComparison P) :
    ∃ φ g : ℕ → ℕ, StrictMono φ ∧ StrictMono g ∧
      CutoffLimits c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      JointBudget c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) ∧
      CompactDistributions c (depths φ N) (depths φ a) (depths φ β) (depths φ Z) g := by
  obtain ⟨φ,g,hφ,hg,hc,hb,ht⟩ := common_selection P hs B h
  exact ⟨φ,g,hφ,hg,hc,hb,distributions_of_joint hg hb ht⟩

end
end TargetReconstruction.UniformOrder
