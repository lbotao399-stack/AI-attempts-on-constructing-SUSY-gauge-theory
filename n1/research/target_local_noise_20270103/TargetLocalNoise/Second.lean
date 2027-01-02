import TargetLocalNoise.Segment

/-! Two contributions to the second derivative of a noisy composition. The motion of the first derivative of the inner argument contributes the first summand. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem second {F : X → Y} {A : E → X} {z : E} (hf : ContDiffAt ℝ 6 F (A z))
    (ha : ContDiffAt ℝ 6 A z) (u : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (F ∘ A) z u =
      fderiv ℝ F (A z) (iteratedFDeriv ℝ 2 A z u) +
      iteratedFDeriv ℝ 2 F (A z) (fun i => fderiv ℝ A z (u i)) := by
  have hd := ha.differentiableAt (by norm_num)
  have hdf := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
  have hda := (ha.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
  have h : (fun y => (fderiv ℝ F (A y)).comp (fderiv ℝ A y)) =ᶠ[𝓝 z]
      fderiv ℝ (F ∘ A) := by
    filter_upwards [ha.eventually (by norm_num),
      ha.continuousAt.eventually (hf.eventually (by norm_num))] with y h1 h2
    exact (fderiv_comp y (h2.differentiableAt (by norm_num))
      (h1.differentiableAt (by norm_num))).symm
  have D := (hdf.hasFDerivAt.comp z hd.hasFDerivAt).clm_comp hda.hasFDerivAt
  rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply,iteratedFDeriv_two_apply,
    (D.congr_of_eventuallyEq h.symm).fderiv]
  rfl

theorem two_bound {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (H : E [×2]→L[ℝ] Y') (L : X →L[ℝ] E) (u : Fin 2 → X) :
    ‖H (fun i => L (u i))‖ ≤ ‖H‖ * ‖L‖^2 * ∏ i, ‖u i‖ := by
  refine (H.le_opNorm _).trans ?_
  rw [Fin.prod_univ_two,Fin.prod_univ_two]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (L.le_opNorm (u 0)) (L.le_opNorm (u 1))
    (norm_nonneg _) (by positivity)) (norm_nonneg H)).trans_eq ?_
  ring

end
end TargetLocalNoise

#print axioms TargetLocalNoise.second
#print axioms TargetLocalNoise.two_bound
