import TargetProductAtlas.TensorDistance

/-! Compact support constraints form a submodule in the Schwartz topology. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {k : ℕ}

def supportModule (K : Set (Sites k)) : Submodule ℂ (TestSpace (Sites k)) where
  carrier := testsOn K
  zero_mem' := support_zero _
  add_mem' := by
    intro f g hf hg
    exact (tsupport_add f g).trans (union_subset hf hg)
  smul_mem' := by
    intro z f hf
    exact (tsupport_smul_subset_right (fun _ : Sites k => z) (f : Sites k → ℂ)).trans hf

end
end TargetReconstruction.UniformOrder
