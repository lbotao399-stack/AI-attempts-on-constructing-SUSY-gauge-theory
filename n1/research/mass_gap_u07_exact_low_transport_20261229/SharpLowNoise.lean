import XuGap.SharpLowResidual

/-!
# Exact low recovery with additive error in the normalized reading

The same cap controls perturbations of the entire normalized output,
also in directions orthogonal to its range.
-/

noncomputable section
open LinearMap XuGap.Sprint07
namespace XuGap.SharpLow

variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] {b : OrthonormalBasis ι ℂ E} {e : ι → ℝ} {q c : ℝ}
    [FiniteDimensional ℂ E] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] {B : E →ₗ[ℂ] Y} (hc : 0 < c) (hc' : c < 1)
    (h : Angle b e q c (retainedSpace B))

include h in
theorem Angle.noise (x : E) (r : Y) :
    let L := project b e q
    (1-c^2)*‖x - fromOutput hc hc' B L (normalized B x + r)‖^2 ≤
      (‖hidden L x‖ + ‖r‖)^2 := by
  let L := project b e q
  let F := fromOutput hc hc' B L
  let k := Real.sqrt (1-c^2)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  have hf : F (normalized B x) = recover hc hc' (retainedSpace B) L x :=
    same_input hc hc' L (retained_orthogonal B) x
  have hv : k*‖x - F (normalized B x)‖ ≤ ‖hidden L x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,hk2,hf]
    exact (h.residual hc hc' (retained_orthogonal B) x).trans_eq
      (eq_sub_of_add_eq' ((project_orthogonal b e q).norm_split x)).symm
  have hr : k*‖F r‖ ≤ ‖r‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,hk2]
    exact output_bound hc hc' B L r
  change (1-c^2)*‖x - F (normalized B x + r)‖^2 ≤ _
  rw [← hk2,← mul_pow,map_add,← sub_sub]
  apply pow_le_pow_left₀ (mul_nonneg hk (norm_nonneg _)) _ 2
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hk).trans ?_
  rw [mul_add]
  exact add_le_add hv hr

#print axioms XuGap.SharpLow.Angle.noise

end XuGap.SharpLow
