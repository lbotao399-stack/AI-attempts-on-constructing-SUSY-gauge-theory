import MovingGram

/-! Projection of the original uncut Gram, including all zero eigenlines. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open LinearMap
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  (B : X →ₗ[ℂ] Y)

theorem gram_line (i : Fin (Module.finrank ℂ Y)) :
    normalized B (adjoint B (gramBasis B i)) =
      ((Real.sqrt (gramEnergy B i) : ℝ) : ℂ) • gramBasis B i := by
  have hi : B (adjoint B (gramBasis B i)) = (gramEnergy B i : ℂ) • gramBasis B i :=
    (gram_symmetric B).apply_eigenvectorBasis rfl i
  apply (gramBasis B).repr.injective
  apply PiLp.ext
  intro j
  rw [normalized_coord,hi,map_smul,map_smul,PiLp.smul_apply,PiLp.smul_apply,
    OrthonormalBasis.repr_self,EuclideanSpace.single_apply]
  split
  next h =>
    subst j
    have h0 : 0 ≤ gramEnergy B i := by rw [← gram_norm]; positivity
    have he : (Real.sqrt (gramEnergy B i))⁻¹ * gramEnergy B i = Real.sqrt (gramEnergy B i) := by
      rcases h0.eq_or_lt with h|h
      · simp [← h]
      · apply mul_left_cancel₀ (Real.sqrt_pos.mpr h).ne'
        rw [← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne',one_mul,← pow_two,
          Real.sq_sqrt h.le]
    simp only [smul_eq_mul,mul_one]
    change (((Real.sqrt (gramEnergy B i))⁻¹ : ℝ) : ℂ) * (gramEnergy B i : ℂ) = _
    rw [← Complex.ofReal_mul,he]
  next => simp

theorem partial_isometry (x : X) :
    normalized B (adjoint (normalized B) (normalized B x)) = normalized B x := by
  apply (gramBasis B).repr.injective
  apply PiLp.ext
  intro i
  rw [normalized_coord, OrthonormalBasis.repr_apply_apply (gramBasis B) (B _) i,
    ← adjoint_inner_left, adjoint_inner_right, gram_line, inner_smul_left, Complex.conj_ofReal,
    ← OrthonormalBasis.repr_apply_apply, ← mul_assoc]
  by_cases h : 0 < gramEnergy B i
  · have he : ((Real.sqrt (gramEnergy B i))⁻¹ : ℝ) * Real.sqrt (gramEnergy B i) = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne'
    change (((Real.sqrt (gramEnergy B i))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (gramEnergy B i) : ℝ) : ℂ) * _ = _
    rw [← Complex.ofReal_mul,he,Complex.ofReal_one,one_mul]
  · rw [normalized_coord]
    simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]

def invisible := LinearMap.id - (adjoint (normalized B)).comp (normalized B)

theorem invis_apply (x : X) : invisible B x = x - adjoint (normalized B) (normalized B x) := rfl

theorem invis_zero (x : X) : B (invisible B x) = 0 := by
  apply (normalized_zero_iff B _).mp
  rw [invis_apply,map_sub,partial_isometry,sub_self]

theorem invis_fix (x : X) (h : B x = 0) : invisible B x = x := by
  rw [invis_apply,(normalized_zero_iff B x).mpr h,map_zero,sub_zero]

theorem split_norm (x : X) :
    ‖invisible B x‖^2 + ‖normalized B x‖^2 = ‖x‖^2 := by
  have hh : ‖adjoint (normalized B) (normalized B x)‖^2 = ‖normalized B x‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),adjoint_inner_left,partial_isometry,
      inner_self_eq_norm_sq]
  rw [invis_apply,norm_sub_sq (𝕜 := ℂ),adjoint_inner_right,inner_self_eq_norm_sq,hh]
  ring

theorem invis_inner (x z : X) (h : B z = 0) :
    ⟪z, invisible B x⟫_ℂ = ⟪z,x⟫_ℂ := by
  rw [invis_apply,inner_sub_right,adjoint_inner_right,(normalized_zero_iff B z).mpr h,
    inner_zero_left,sub_zero]

theorem normalized_lift (x : X) (h : invisible B x = 0) :
    ∃ y : Y, adjoint (normalized B) y = x ∧ ‖y‖ = ‖x‖ := by
  have he := split_norm B x
  rw [h,norm_zero] at he
  rw [invis_apply] at h
  exact ⟨normalized B x,(sub_eq_zero.mp h).symm,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)⟩

#print axioms XuGap.MovingObserver.gram_line
#print axioms XuGap.MovingObserver.partial_isometry
#print axioms XuGap.MovingObserver.invis_apply
#print axioms XuGap.MovingObserver.invis_zero
#print axioms XuGap.MovingObserver.invis_fix
#print axioms XuGap.MovingObserver.split_norm
#print axioms XuGap.MovingObserver.invis_inner
#print axioms XuGap.MovingObserver.normalized_lift

end XuGap.MovingObserver
