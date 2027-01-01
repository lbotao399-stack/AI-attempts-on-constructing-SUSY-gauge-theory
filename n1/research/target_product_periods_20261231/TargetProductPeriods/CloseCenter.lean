import TargetProductPeriods.RawEquivalence
import TargetProductPeriods.SmallOrders

/-! A fixed unit-mass test detects each required scalar at the origin. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

theorem close_unique {A : ArrayForm (Sites k)} {f : TestSpace (Sites k)} {z w : ℂ}
    (hz : Close A f z) (hw : Close A f w) : z = w := by
  by_contra h
  have hd := half_pos (dist_pos.mpr h)
  obtain ⟨m,h₁,h₂⟩ := ((hz _ hd).and (hw _ hd)).exists
  obtain ⟨n,h₃,h₄⟩ := (h₁.and h₂).exists
  rw [← dist_eq_norm] at h₃ h₄
  linarith [dist_triangle_left z w (A m n f)]

theorem ProductClose.center (h : ProductClose G j c N a β Z)
    (P : Path c N a β Z) (hs : CenteredRows N c) (E : Euclidean o G) :
    CenteredPoints G j := by
  intro v
  obtain ⟨b,hb,he⟩ := one_test
  let l : Fin 1 → Paper.Field := fun _ => .bilinear v
  have h₁ := h 1 l _ (singleton_box hb)
  have h₂ := error_of_exact (l := l) P (singleton_box hb) 0
    (hs.mono fun _ hm => hm.mono fun _ hn => physical_single _ P.cutoff hn _ _)
  exact (one_pairing (j := j) E v he).symm.trans (close_unique h₁ h₂)

end
end TargetReconstruction.UniformOrder
