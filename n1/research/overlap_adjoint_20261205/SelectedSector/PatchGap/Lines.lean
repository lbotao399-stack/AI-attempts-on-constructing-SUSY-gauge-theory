import HeldChart.Inverse

/-! Recover the Fréchet derivative from the actual directional derivatives. The domain is real throughout. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open Filter Topology
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem along (v : E) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa only [one_smul,id_eq] using (hasDerivAt_id (0:ℝ)).smul_const v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem read_line {f : E → F} (h : DifferentiableAt ℝ f 0) (v : E) :
    HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 := by
  have b : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact h.hasFDerivAt
  exact b.comp_hasDerivAt _ (along v)

omit [FiniteDimensional ℝ E] in
theorem id_lines {f : E → E} (h : ContDiff ℝ ω f)
    (d : ∀ v, HasDerivAt (fun t : ℝ => f (t • v)) v 0) :
    HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
  have b := h.differentiable (by simp) 0
  have c : fderiv ℝ f 0 = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
    ext v : 1
    exact (read_line b v).unique (d v)
  rw [← c]
  exact b.hasFDerivAt

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.along
#print axioms XuGap.PatchGap.read_line
#print axioms XuGap.PatchGap.id_lines
