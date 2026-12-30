import GoT.Compat
import GoT.Defs

/-!
# The two-charge Gram matrix
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def gram (v : Fin 2 → H) : M2 := Matrix.of fun i j => ⟪v i,v j⟫_ℂ

theorem gram_pos (v : Fin 2 → H) : (gram v).PosSemidef := by
  constructor
  · apply Matrix.ext
    intro i j
    exact inner_conj_symm _ _
  · intro x
    have e : star x ⬝ᵥ (gram v *ᵥ x) =
        ⟪∑ i, x i • v i, ∑ i, x i • v i⟫_ℂ := by
      simp only [dotProduct,Matrix.mulVec,Pi.star_apply,gram,Matrix.of_apply,Finset.mul_sum,
        sum_inner,inner_sum,inner_smul_left,inner_smul_right,starRingEnd_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e,inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow]
    exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

#print axioms SUSYCone.gram
#print axioms SUSYCone.gram_pos
end SUSYCone
