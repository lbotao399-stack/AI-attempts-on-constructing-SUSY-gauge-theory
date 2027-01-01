import ChargeLimit.CoordinateForm

/-! Unnormalized squared distance between the actual SU(2) matrices, and its local comparison with chart displacement. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

def distance (U V : GaugeField N) := ∑ d : Fin 4, ∑ x : Lattice N, ‖(U (x,d)).val - (V (x,d)).val‖^2

lemma triangle (U V : GaugeField N) : distance U V ≤ 2 * (linkSq chord U + linkSq chord V) := by
  have h (g h : SU2) : ‖g.val - h.val‖^2 ≤ 2*(chord g ^ 2 + chord h ^ 2) := by
    have he : ‖g.val - h.val‖ ≤ chord g + chord h := by
      simpa only [sub_sub_sub_cancel_right,chord] using norm_sub_le (g.val - 1) (h.val - 1)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg (chord g-chord h)]
  simp only [distance,linkSq,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _ _

lemma vector_sq (v : Vec) : ‖v‖^2 ≤ ∑ a, (v a)^2 := by
  have hs : 0 ≤ ∑ a, (v a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hs).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a => ?_
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f:=fun a => (v a)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

lemma bounded (r : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ u v : Vec, ‖u‖ ≤ r → ‖v‖ ≤ r →
    ‖(link u).val - (link v).val‖ ≤ K * ‖u-v‖ := by
  let f := fun v => (link v).val
  have hd : Continuous (fderiv ℝ f) := link_smooth.continuous_fderiv (by norm_num)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Vec) r).exists_bound_of_continuousOn (f:=fderiv ℝ f) hd.continuousOn
  refine ⟨max 1 K,lt_of_lt_of_le one_pos (le_max_left _ _),fun u v hu hv => ?_⟩
  exact (convex_closedBall (0:Vec) r).norm_image_sub_le_of_norm_fderiv_le
    (f:=f) (fun y _ => link_smooth.differentiable (by norm_num) y)
    (fun y hy => (hK y hy).trans (le_max_right _ _))
    (by rwa [mem_closedBall,dist_zero_right]) (by rwa [mem_closedBall,dist_zero_right])

end Coordinates

end ChargeLimit.Chart
