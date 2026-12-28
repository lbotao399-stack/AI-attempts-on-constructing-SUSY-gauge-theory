import XuGap.WickMatrix
import XuGap.FrameMatrix

/-!
# Pull back polynomial coordinates by the transpose in Euclidean axes
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


def inverseWick (M : CartMatrix) (w : Momentum) (j : Fin 4) : ℂ :=
  ∑ k, M k j * wickHalf 0 j / wickHalf 0 k * (w k:ℂ)

theorem inverseWick_real (S : Momentum ≃ₗᵢ[ℝ] Momentum) (w : Momentum) (j : Fin 4) :
    inverseWick (wickMatrix S) w j = (S.symm w j:ℂ) := by
  rw [inverseWick,← euclidAxis_inner j (S.symm w),← S.inner_map_map,
    LinearIsometryEquiv.apply_symm_apply,PiLp.inner_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [wickMatrix_column,wickCoord,mul_div_cancel_left₀ _ (wickHalf_zero _)]
  simp [RCLike.inner_apply,mul_comm]

theorem inverseWick_entire {M : ℂ → CartMatrix}
    (h : ∀ j k, Differentiable ℂ (fun z => M z j k)) (w : Momentum) (j : Fin 4) :
    Differentiable ℂ (fun z => inverseWick (M z) w j) := by
  exact Differentiable.sum fun k _ => (((h k j).mul_const _).div_const _).mul_const _

#print axioms XuGap.inverseWick_real
#print axioms XuGap.inverseWick_entire

end XuGap
