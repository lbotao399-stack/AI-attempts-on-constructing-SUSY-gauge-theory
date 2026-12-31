import XuGap.SliceOrbit

/-!
# Two integrals of matrix elements of the bounded blocks

The time variable is shifted after the spatial integral. Both
changes use genuine Bochner integrability of the interval blocks.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

variable [CompleteSpace H]

theorem operator_inner_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {g : Y → H →L[ℂ] H} (h : Integrable g μ) (u v : H) :
    ⟪u,(∫ x, g x ∂μ) v⟫_ℂ = ∫ x, ⟪u,g x v⟫_ℂ ∂μ := by
  let R : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)
  exact (R.integral_comp_comm h).symm

variable {D : ℝ → H →L[ℂ] H} {C : ℝ} {m : ℕ}

end XuGap
