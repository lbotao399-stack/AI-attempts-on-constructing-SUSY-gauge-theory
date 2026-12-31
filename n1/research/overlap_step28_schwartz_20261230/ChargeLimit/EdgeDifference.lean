import ChargeLimit.SpatialPhase
import ChargeLimit.CharacterOrder
import ChargeLimit.EdgeGroup

/-! The exact comparison of spatial and temporal differences. It
uses one heat slice and only the norms of two finite differences. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}

def Difference (J : ℝ → Three → EndOp E) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ a : Three, ‖a‖ ≤ t → ∀ v,
    ‖J t a v - J t 0 v‖ ≤ ‖v - J t 0 v‖

variable {R : Rep E}

theorem Forward.difference (hr : Forward R) : Difference hr.flow.spatial := by
  intro t ht a ha v
  let J (b : Three) := hr.element (tick t + locate b)
  change ‖(R.algebra.subtype (J a - J 0)) v‖ ≤
    ‖(R.algebra.subtype (1 - J 0)) v‖
  apply Comparisons.compare
  intro φ
  rw [map_sub,map_sub,map_one]
  unfold J
  rw [hr.element_val (spatial_future ht a),hr.element_val (spatial_future ht 0)]
  by_cases hl : Live φ
  · rw [hl.signal_eq,hl.signal_eq,phase_eq,phase_eq]
    exact phase_difference (hl.allowed hr) ha
  simp [silent hl]

theorem Nondegenerate.difference (h : Nondegenerate K) : Difference K.spatial := by
  intro t ht a ha v
  have he (b : Three) : K.spatial t b = h.forward.flow.spatial t b :=
    h.eq_flow (spatial_future ht b)
  rw [he,he]
  exact h.forward.difference t ht a ha v

end ChargeLimit.Heat
