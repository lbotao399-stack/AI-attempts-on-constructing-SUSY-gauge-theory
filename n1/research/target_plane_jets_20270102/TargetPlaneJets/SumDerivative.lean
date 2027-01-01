import TargetPlaneJets.Absolute

/-! Compute the Fréchet derivative of the entire sum on arbitrary momentum balls. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
variable (χ : Test d) (hc : HasCompactSupport ⇑χ)
  {b : Fin r → Chart d → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
open Step16Joint
variable {a : Chart d} {δ : ℝ}
variable {T : Trans r → Test d →L[ℂ] ℂ}
variable (s : Fits a δ χ) (q : Prices a δ T)
include s q in
theorem sum_derivative (l : List (Fin r)) (p : Chart r) :
    HasFDerivAt (series χ hc hb T l)
      (gradient fun i => series χ hc hb T (i::l) p) p := by
  let R := ‖p‖ + 1
  obtain ⟨U,u,h⟩ := upper χ hc hb s q l R
  have hp : p ∈ Metric.ball (0 : Chart r) R := by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_add_one _
  rw [← (slope_sum χ hc hb s q l p).tsum_eq]
  refine hasFDerivAt_tsum_of_isPreconnected (f:=term χ hc hb T l)
    (f':=slopes χ hc hb T l) u Metric.isOpen_ball
    (convex_ball (0 : Chart r) R).isPreconnected
    (fun z y _ => box_derivative χ hc (shift_smooth hb (vector z)) (T z) l y)
    ?_ hp (finite_price χ hc hb s q l p) hp
  intro z y hy
  rw [Metric.mem_ball,dist_zero_right] at hy
  exact h z y hy.le

include s q in
theorem continuous_jets (l : List (Fin r)) : ContDiff ℝ ∞ (series χ hc hb T l) := by
  have der (u : List (Fin r)) := sum_derivative χ hc hb s q u
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing l with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun p => (der l p).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun p => (der l p).differentiableAt,
      fun h => False.elim (WithTop.coe_ne_top (a:=(n : ℕ∞)) h),?_⟩
    rw [show fderiv ℝ (series χ hc hb T l) =
      fun p => gradient (fun i => series χ hc hb T (i::l) p) from funext fun p => (der l p).fderiv]
    exact gradient_smooth (F:=fun p i => series χ hc hb T (i::l) p) (fun i => ih (i::l))

end
end TargetPlaneJets

#print axioms TargetPlaneJets.sum_derivative
#print axioms TargetPlaneJets.continuous_jets
