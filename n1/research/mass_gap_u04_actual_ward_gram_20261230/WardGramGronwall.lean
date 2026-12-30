import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A finite-mesh estimate with the value at the upper endpoint

No continuity or differentiability of the function is needed.
-/

noncomputable section
open Filter Topology
namespace XuGap.WardGram

theorem mesh_step {u v d b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (h : v-u ≤ d*v) (he : d*(1+b) ≤ b) : v ≤ Real.exp b * u := by
  have h1 := mul_le_mul_of_nonneg_right he hv
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+b by linarith)
  have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp b) hu
  linarith

#print axioms XuGap.WardGram.mesh_step

end XuGap.WardGram
