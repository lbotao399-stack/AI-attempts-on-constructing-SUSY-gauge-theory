import XuGap.Sprint07SpectralRows

/-!
The Gram normalization is performed on the full observer, before any
regular cut. The reciprocal square root has value zero on the null space.
-/

noncomputable section
namespace XuGap.Sprint07
open LinearMap
open scoped InnerProductSpace

variable {𝕜 E Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  (B : E →ₗ[𝕜] Y)

theorem gram_symmetric : (B.comp (adjoint B)).IsSymmetric := by
  intro x y
  rw [comp_apply, comp_apply, ← adjoint_inner_right B, ← adjoint_inner_left B (adjoint B y) x]

def gramBasis := (gram_symmetric B).eigenvectorBasis (n := Module.finrank 𝕜 Y) rfl

def gramEnergy := (gram_symmetric B).eigenvalues (n := Module.finrank 𝕜 Y) rfl

theorem gram_norm (i : Fin (Module.finrank 𝕜 Y)) :
    ‖adjoint B (gramBasis B i)‖^2 = gramEnergy B i := by
  have hi : B (adjoint B (gramBasis B i)) = (gramEnergy B i : 𝕜) • gramBasis B i :=
    (gram_symmetric B).apply_eigenvectorBasis rfl i
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), adjoint_inner_left, hi, inner_smul_right,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow, mul_one]

/-- (B B†)^{+1/2} B, with the inverse square root taken on positive
Gram eigenvalues only. -/
def normalized : E →ₗ[𝕜] Y :=
  (gramBasis B).repr.symm.toLinearEquiv.toLinearMap.comp
    ((rows (gramBasis B) (fun i => (Real.sqrt (gramEnergy B i))⁻¹)).comp B)

theorem normalized_coord (x : E) (i : Fin (Module.finrank 𝕜 Y)) :
    (gramBasis B).repr (normalized B x) i =
      ((Real.sqrt (gramEnergy B i))⁻¹ : ℝ) * (gramBasis B).repr (B x) i := by
  change (gramBasis B).repr ((gramBasis B).repr.symm (rows _ _ (B x))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem normalized_zero_iff (x : E) : normalized B x = 0 ↔ B x = 0 := by
  constructor
  · intro h
    apply (gramBasis B).repr.injective
    rw [map_zero]
    apply PiLp.ext
    intro i
    change (gramBasis B).repr (B x) i = 0
    by_cases hi : 0 < gramEnergy B i
    · have hh := normalized_coord B x i
      rw [h, map_zero, PiLp.zero_apply] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left
        (RCLike.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hi).ne'))
    · have hz : adjoint B (gramBasis B i) = 0 := by
        have hn := (gram_norm B i).le.trans (le_of_not_gt hi)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
      rw [OrthonormalBasis.repr_apply_apply, ← adjoint_inner_left, hz, inner_zero_left]
  · intro h
    rw [normalized, comp_apply, comp_apply, h, map_zero, map_zero]

theorem normalized_kernel : ker (normalized B) = ker B := by
  ext x
  exact normalized_zero_iff B x

end XuGap.Sprint07

#print axioms XuGap.Sprint07.gram_symmetric
#print axioms XuGap.Sprint07.gramBasis
#print axioms XuGap.Sprint07.gramEnergy
#print axioms XuGap.Sprint07.gram_norm
#print axioms XuGap.Sprint07.normalized
#print axioms XuGap.Sprint07.normalized_coord
#print axioms XuGap.Sprint07.normalized_zero_iff
#print axioms XuGap.Sprint07.normalized_kernel
