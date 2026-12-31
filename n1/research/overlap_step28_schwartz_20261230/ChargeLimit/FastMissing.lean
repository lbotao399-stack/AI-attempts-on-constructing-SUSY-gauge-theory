import ChargeLimit.FastTail
import ChargeLimit.FastInitial

/-! Error from the complement of the union of sampled cells. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

lemma missing {T : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hu : ‖u‖ ≤ R)
    (hK : Controls (degree k+j) m f K) (hT : 0 ≤ T) (ht : Tail N a j f R T) :
    ‖(∫ y, tiled N a f u y) - ∫ x, f x‖ ≤
      T * ((1+R)^(degree k+j) * K) * mass k := by
  have hR := (norm_nonneg u).trans hu
  have hk := hK.nonneg
  rw [← integral_add_right_eq_self f u,
    ← integral_sub (tiled_integrable _ _ _ _) ((integrable f).comp_add_right u)]
  apply integral_le_mass
  intro x
  by_cases h : ∃ z : Fin k → Lattice N, x ∈ cell a (sample a z)
  · obtain ⟨z,hz⟩ := h
    rw [tiled_eq ha f u hz,sub_self,norm_zero,mul_zero]
    positivity
  push Not at h
  rw [tiled_zero _ _ _ _ h,zero_sub,norm_neg]
  exact tail_point ha ha' hu hK hT ht x (le_of_not_gt fun e => h _ (cover ha e))

end ChargeLimit.Cubes
