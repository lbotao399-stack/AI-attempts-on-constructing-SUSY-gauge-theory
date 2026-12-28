import ChainBoundary

/-!
# Away from the finite oscillator ground line
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι : Type} [Fintype ι] {L : ℕ} [NeZero L]

variable (p : Orbit ι L)

def keep (u : Line ι) : Line ι := (chainSpace p).orthogonalProjection u

theorem front_residual (h : speed L ≤ 1/16) (v : Line ι) :
    Real.sqrt (speed L) * ‖v - keep p v‖ ≤ ‖shiftFront p.forward (rates p) v‖ := by
  have hv : v - keep p v ∈ LinearMap.range (backRows p) := by
    have a := (chainSpace p).sub_orthogonalProjection_mem_orthogonal v
    rw [chainSpace,orthogonal_orthogonal] at a
    exact a
  obtain ⟨w,e⟩ := hv
  by_cases z : w = 0
  · rw [←e,z,map_zero,norm_zero,mul_zero]
    exact norm_nonneg _
  have a := norm_inner_le_norm (𝕜:=ℂ) (w:Line ι) (shiftFront p.forward (rates p) v)
  rw [←back_inner] at a
  change ‖⟪backRows p w,v⟫_ℂ‖ ≤ ‖w‖ * _ at a
  have ort : ⟪backRows p w, keep p v⟫_ℂ = 0 :=
    (mem_orthogonal _ _).mp ((chainSpace p).orthogonalProjection v).property _
      (LinearMap.mem_range_self _ w)
  have eq : ⟪backRows p w, v⟫_ℂ = ⟪backRows p w,backRows p w⟫_ℂ := by
    conv_rhs => arg 2; rw [e]
    rw [inner_sub_right,ort,sub_zero]
  rw [eq,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at a
  rw [←e]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr z)
  linarith only [a,mul_le_mul_of_nonneg_right (back_lower p h w) (norm_nonneg (backRows p w))]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.front_residual
