import XuGap.SharpLowPolar
import XuGap.Sprint07SingularGram
import Mathlib.Tactic.FieldSimp

/-!
# The original uncut reciprocal Gram at all ranks

Expand the output in the already registered Gram basis. The source
uses zero on the null space, so no denominator there is needed.
-/

noncomputable section
open LinearMap XuGap.Sprint07
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ Y] (B : E →ₗ[ℂ] Y)

theorem reciprocal (r : ℝ) (hr : 0 < r) :
    ((Real.sqrt r)⁻¹ : ℝ) * ((Real.sqrt r)⁻¹ * r) = 1 := by
  rw [← mul_assoc,← mul_inv,← sq,Real.sq_sqrt hr.le,inv_mul_cancel₀ hr.ne']

variable (i : Fin (Module.finrank ℂ Y))

theorem gram_column : B (adjoint B (gramBasis B i)) =
    (gramEnergy B i : ℂ) • gramBasis B i :=
  (gram_symmetric B).apply_eigenvectorBasis rfl i

theorem normalized_column :
    normalized B (adjoint B (gramBasis B i)) =
      (((Real.sqrt (gramEnergy B i))⁻¹ * gramEnergy B i : ℝ) : ℂ) • gramBasis B i := by
  apply (gramBasis B).repr.injective
  apply PiLp.ext
  intro j
  rw [normalized_coord,gram_column,map_smul,map_smul,PiLp.smul_apply,PiLp.smul_apply,
    smul_eq_mul,smul_eq_mul,Complex.ofReal_mul]
  by_cases h : j = i
  · subst j
    rw [mul_assoc]
    rfl
  · simp [OrthonormalBasis.repr_self,EuclideanSpace.single_apply,h,Ne.symm h]

theorem output_coord (y : Y) :
    (gramBasis B).repr (normalized B (adjoint (normalized B) y)) i =
      (((Real.sqrt (gramEnergy B i))⁻¹ *
        ((Real.sqrt (gramEnergy B i))⁻¹ * gramEnergy B i) : ℝ) : ℂ) *
      (gramBasis B).repr y i := by
  rw [normalized_coord,OrthonormalBasis.repr_apply_apply,← adjoint_inner_left,
    adjoint_inner_right,normalized_column,inner_smul_left,OrthonormalBasis.repr_apply_apply,
    Complex.conj_ofReal,Complex.ofReal_mul,mul_assoc,Complex.ofReal_mul,Complex.ofReal_mul,
    mul_assoc,mul_assoc]
  rfl

theorem normalized_polar : Polar (normalized B) := by
  intro x
  apply (gramBasis B).repr.injective
  apply PiLp.ext
  intro j
  rw [output_coord]
  by_cases hj : 0 < gramEnergy B j
  · rw [reciprocal _ hj,Complex.ofReal_one,one_mul]
  · rw [normalized_coord,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hj)]
    simp

theorem original_kernel (x : E) : initial (normalized B) x = 0 ↔ B x = 0 :=
  ((normalized_polar B).kernel x).trans (normalized_zero_iff B x)

theorem original_fix (x : E) : B (initial (normalized B) x) = B x := by
  have h := (normalized_polar B).orthogonal.kill x
  rw [original_kernel,hidden_apply,map_sub,sub_eq_zero] at h
  exact h.symm

#print axioms XuGap.SharpLow.reciprocal
#print axioms XuGap.SharpLow.gram_column
#print axioms XuGap.SharpLow.normalized_column
#print axioms XuGap.SharpLow.output_coord
#print axioms XuGap.SharpLow.normalized_polar
#print axioms XuGap.SharpLow.original_kernel
#print axioms XuGap.SharpLow.original_fix

end XuGap.SharpLow
