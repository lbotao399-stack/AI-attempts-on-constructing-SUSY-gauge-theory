import Su2Joint.Tags
import Su2Iteration.Products

/-! The counting row norm and the Hermitian square of a rectangular matrix. These identities apply to the coisometries on all physical levels. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I J : Type} [Fintype I] [Fintype J]

theorem row_energy (u : Test I) : (u ⬝ᵥ star u) = (↑(len u ^ 2):ℂ) := by
  rw [len_sq,dotProduct,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change u i * conj (u i) = _
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem matrix_energy (A : Matrix I J ℂ) (u : Test I) :
    ((len (u ᵥ* A)^2:ℝ):ℂ) = (u ᵥ* (A * Aᴴ)) ⬝ᵥ star u := by
  rw [← row_energy,Matrix.star_vecMul,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
theorem length_isometry (A : Matrix I J ℂ) (h : A * Aᴴ = 1) (u : Test I) :
    len (u ᵥ* A) = len u := by
  have he := matrix_energy A u
  rw [h,Matrix.vecMul_one,row_energy,Complex.ofReal_inj] at he
  exact (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp he

theorem orthogonal_split (A : Matrix I J ℂ) (h : A * Aᴴ = 1) (v : Test J) :
    len (v ᵥ* (1 - Aᴴ * A)) ^ 2 + len (v ᵥ* Aᴴ) ^ 2 = len v ^ 2 := by
  have hh : (1 - Aᴴ*A) * (1-Aᴴ*A)ᴴ = 1 - Aᴴ*A := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc Aᴴ A (Aᴴ*A),← Matrix.mul_assoc A Aᴴ A,h,
      Matrix.one_mul,sub_self,sub_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,matrix_energy,matrix_energy,hh,Matrix.conjTranspose_conjTranspose,
    Matrix.vecMul_sub,Matrix.vecMul_one,sub_dotProduct,sub_add_cancel,row_energy]

theorem length_adjoint (A : Matrix I J ℂ) (h : A * Aᴴ = 1) (v : Test J) :
    len (v ᵥ* Aᴴ) ≤ len v := by
  apply (sq_le_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [← orthogonal_split A h v]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem row_unitary_bound (A : Matrix I J ℂ) (u : Test I) :
    len (u ᵥ* A) ≤ ‖A‖ * len u := by
  have he {K : Type} [Fintype K] (v : Test K) : len (star v) = len v := by
    apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
    simp [len_sq]
  rw [← he (u ᵥ* A),Matrix.star_vecMul,← Matrix.l2_opNorm_conjTranspose A,← he u]
  exact Matrix.l2_opNorm_mulVec Aᴴ ((EuclideanSpace.equiv I ℂ).symm (star u))

end XuGap.Su2Construction.Joint
end
