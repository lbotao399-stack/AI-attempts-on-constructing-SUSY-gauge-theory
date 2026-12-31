import TargetProductPeriods.TestRectangle
import TargetProductPeriods.GaugeTensor
import TargetProductPeriods.DoubleData

/-! Restriction of the original bounds to product boxes uses no new physical estimate. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem CommonOrder.products (h : Separated D) (H : CommonOrder A (rectangle D)) :
    ProductOrder A D := by
  obtain ⟨s,hs⟩ := H
  obtain ⟨L,t,hL,ht⟩ := tensor_gauge k s
  refine ⟨fun _ => t,?_⟩
  filter_upwards [hs] with m hm
  obtain ⟨B,hB,hb⟩ := hm
  refine ⟨B*L,mul_nonneg hB hL,?_⟩
  filter_upwards [hb] with n hn
  intro u hu
  rw [mul_assoc]
  exact (hn _ (hu.on_rectangle h)).trans (mul_le_mul_of_nonneg_left (ht u) hB)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

set_option maxHeartbeats 1000000 in
theorem estimates_of_lattice (L : LatticeLimit G j c N a β Z) :
    ProductEstimates c N a β Z := by
  intro k l D h
  exact CommonOrder.products h ((lattice_iff.mp L).2 k l _ (isCompact_univ_pi h.compact) h.ordered)

end
end TargetReconstruction.UniformOrder
