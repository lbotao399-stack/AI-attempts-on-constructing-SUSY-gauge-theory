import TargetLocalNoise.High

/-! The old scalar is evaluated only on the supplied radial segment at the base point. A fixed increment bound works for the value, derivative and Hessian. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
open TargetLocalWard
theorem increment {F : X → Y} {w : X} {M : ℝ}
    (hf : ∀ x ∈ segment ℝ 0 w, Outer F x M) {k : ℕ} (hk : k < 6) :
    ‖iteratedFDeriv ℝ k F w - iteratedFDeriv ℝ k F 0‖ ≤ M * ‖w‖ := by
  have hs : Convex ℝ (segment ℝ 0 w) := convex_segment (0:X) w
  simpa only [sub_zero] using hs.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hf x hx).1.differentiableAt_iteratedFDeriv
      (m:=k) (by exact_mod_cast hk))
    (fun x hx => by rw [norm_fderiv_iteratedFDeriv]; exact (hf x hx).2 (k+1) hk)
    (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)

theorem segment_value {F : X → Y} {w : X} {M : ℝ}
    (hf : ∀ x ∈ segment ℝ 0 w, Outer F x M) (h0 : F 0 = 0) :
    ‖F w‖ ≤ M * ‖w‖ := by
  have h := increment hf (by decide : 0 < 6)
  have hv : iteratedFDeriv ℝ 0 F 0 = 0 := by
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero,h0,norm_zero]
  rwa [hv,sub_zero,norm_iteratedFDeriv_zero] at h

theorem segment_slope {F : X → Y} {w : X} {M : ℝ}
    (hf : ∀ x ∈ segment ℝ 0 w, Outer F x M) (h0 : fderiv ℝ F 0 = 0) :
    ‖fderiv ℝ F w‖ ≤ M * ‖w‖ := by
  have h := increment hf (by decide : 1 < 6)
  have h1 : iteratedFDeriv ℝ 1 F 0 = 0 := by
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_one, h0, norm_zero]
  rwa [h1,sub_zero,norm_iteratedFDeriv_one] at h

end
end TargetLocalNoise

#print axioms TargetLocalNoise.increment
#print axioms TargetLocalNoise.segment_value
#print axioms TargetLocalNoise.segment_slope
