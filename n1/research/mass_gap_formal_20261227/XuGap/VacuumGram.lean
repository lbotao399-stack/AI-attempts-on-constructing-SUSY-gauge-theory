import XuGap.VacuumPolar
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite positive Gram matrices from simultaneous spectral limits
-/
noncomputable section
open MeasureTheory Filter Topology Set Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
namespace XuGap

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
  {x : ℝ → I → H} {G : Matrix I I ℂ}

theorem gram_combination (y : I → H) (c : I → ℂ) :
    ⟪∑ i, c i • y i,∑ j, c j • y j⟫_ℂ =
      star c ⬝ᵥ (Matrix.of (fun i j => ⟪y i,y j⟫_ℂ)) *ᵥ c := by
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,dotProduct,
    mulVec,of_apply,Pi.star_apply,Finset.mul_sum,starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_combination_limit
    (h : ∀ i j, Tendsto (fun r => ⟪x r i,x r j⟫_ℂ) (𝓝[>] 0) (𝓝 (G i j)))
    (c : I → ℂ) :
    Tendsto (fun r => ⟪∑ i, c i • x r i,∑ j, c j • x r j⟫_ℂ) (𝓝[>] 0)
      (𝓝 (star c ⬝ᵥ G *ᵥ c)) := by
  simp only [gram_combination,dotProduct,mulVec,of_apply]
  exact tendsto_finset_sum _ fun i _ =>
    (tendsto_finset_sum _ fun j _ => (h i j).mul_const (c j)).const_mul _

theorem gram_positive
    (h : ∀ i j, Tendsto (fun r => ⟪x r i,x r j⟫_ℂ) (𝓝[>] 0) (𝓝 (G i j))) :
    G.PosSemidef := by
  constructor
  · apply Matrix.ext
    intro i j
    rw [conjTranspose_apply]
    refine tendsto_nhds_unique ?_ (h i j)
    simpa only [Complex.star_def,inner_conj_symm] using (h j i).star
  intro c
  apply ge_of_tendsto (gram_combination_limit h c)
  filter_upwards with r
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

theorem gram_realization (h : G.PosSemidef) :
    ∃ y : I → EuclideanSpace ℂ I, ∀ i j, ⟪y i,y j⟫_ℂ = G i j := by
  classical
  obtain ⟨B,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp h
  refine ⟨fun i => (WithLp.equiv 2 (I → ℂ)).symm (fun j => B j i),fun i j => ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Matrix.mul_apply]
  simp only [Equiv.apply_symm_apply,Pi.star_apply,conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

#print axioms XuGap.gram_combination
#print axioms XuGap.gram_combination_limit
#print axioms XuGap.gram_positive
#print axioms XuGap.gram_realization

end XuGap
