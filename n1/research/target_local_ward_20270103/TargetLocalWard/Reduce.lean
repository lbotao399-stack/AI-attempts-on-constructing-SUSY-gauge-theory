import TargetLocalWard.Ward

/-! Subtract arbitrary gradient representatives before estimating the Hessian. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
theorem horizontal (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (u v : Frame N) {x y : Frame N} (hx : OnGradient P x) (hy : OnGradient P y) :
    hess (readField ρ f) (u - x) (v - y) = hess (readField ρ f) u v := by
  rw [map_sub,map_sub]
  change hess (readField ρ f) u v - hess (readField ρ f) x v -
      (hess (readField ρ f) u y - hess (readField ρ f) x y) = _
  rw [ward_left h hd hx,ward_left h hd hx,ward_right h hd u hy,sub_zero,sub_zero,sub_zero]

theorem after_removal (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (u v : Frame N) {x y : Frame N} (hx : OnGradient P x) (hy : OnGradient P y) :
    ‖hess (readField ρ f) u v‖ ≤ ‖hess (readField ρ f)‖ * ‖u - x‖ * ‖v - y‖ := by
  rw [← horizontal h hd u v hx hy]
  exact ((hess (readField ρ f) (u - x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hess (readField ρ f)).le_opNorm _) (norm_nonneg _))

theorem based_remove {o : Lattice N} (h : BasedLaw ρ P o f)
    (hd : DifferentiableAt ℝ (readField ρ f) 0) (u : Frame N)
    {x : Frame N} (hx : OnGradient P x) :
    ‖fderiv ℝ (readField ρ f) 0 u‖ ≤ ‖fderiv ℝ (readField ρ f) 0‖ * ‖u - x‖ := by
  simpa only [map_sub,based_first h hd hx,sub_zero] using
    (fderiv ℝ (readField ρ f) 0).le_opNorm (u - x)

end
end TargetLocalWard

#print axioms TargetLocalWard.horizontal
#print axioms TargetLocalWard.after_removal
#print axioms TargetLocalWard.based_remove
