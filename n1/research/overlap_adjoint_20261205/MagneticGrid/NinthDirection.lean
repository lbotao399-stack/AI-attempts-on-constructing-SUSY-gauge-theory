import TrialDelay

/-!
# The ninth direction would contradict a codimension-eight kernel estimate
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 490000
set_option maxRecDepth 4000

open Module Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {c : ℝ} {L : E →ₗ[ℂ] E} {x y z : E}

theorem orthogonal_three (xy : ⟪x,y⟫_ℂ=0) (xz : ⟪x,z⟫_ℂ=0) (yz : ⟪y,z⟫_ℂ=0) :
    ‖x+(y+z)‖^2 = ‖x‖^2+‖y‖^2+‖z‖^2 := by
  have e : ⟪x,y+z⟫_ℂ=0 := by rw [inner_add_right,xy,xz,zero_add]
  have a := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e
  have b := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ yz
  simp only [←sq] at a b
  rw [a,b,add_assoc]

theorem three_zero (hc : 0 < c)
    (xy : ⟪x,y⟫_ℂ=0) (xz : ⟪x,z⟫_ℂ=0) (yz : ⟪y,z⟫_ℂ=0)
    (lx : ‖L x‖ ≤ c*‖x‖) (ly : ‖L y‖ ≤ c*‖y‖) (lz : ‖L z‖ ≤ c*‖z‖)
    (hi : 2*c*‖x+(y+z)‖ ≤ ‖L (x+(y+z))‖) :
    x=0 ∧ y=0 ∧ z=0 := by
  have e : 2*‖x+(y+z)‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    apply (mul_le_mul_left hc).mp
    rw [map_add,map_add] at hi
    linarith only [hi,norm_add_le (L x) (L y + L z),norm_add_le (L y) (L z),lx,ly,lz]
  have t := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow,orthogonal_three xy xz yz] at t
  have a : ‖x‖^2 + ‖y‖^2 + ‖z‖^2 ≤ 0 := by
    linarith only [t,sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖y‖-‖z‖),sq_nonneg (‖z‖-‖x‖)]
  refine ⟨norm_le_zero_iff.mp ?_,norm_le_zero_iff.mp ?_,norm_le_zero_iff.mp ?_⟩ <;>
    nlinarith [sq_nonneg ‖x‖,sq_nonneg ‖y‖,sq_nonneg ‖z‖]

variable [FiniteDimensional ℂ E]

theorem ninth_direction (A B K : Submodule ℂ E)
    (ab : B ≤ Aᗮ) (six : finrank ℂ A=6) (two : finrank ℂ B=2)
    (size : finrank ℂ Kᗮ ≤ 8) (hc : 0 < c)
    (la : ∀ u ∈ A, ‖L u‖ ≤ c*‖u‖) (lb : ∀ v ∈ B, ‖L v‖ ≤ c*‖v‖)
    (hi : ∀ v ∈ K, 2*c*‖v‖ ≤ ‖L v‖)
    (w : E) (wa : w ∈ Aᗮ) (wb : w ∈ Bᗮ) :
    c*‖w‖ ≤ ‖L w‖ := by
  by_contra! bad
  have hw : w ≠ 0 := by intro h; simp [h] at bad
  let R : (A × B × ℂ) →ₗ[ℂ] Kᗮ := Kᗮ.orthogonalProjection.toLinearMap.comp
    (A.subtype.coprod (B.subtype.coprod (LinearMap.toSpanSingleton ℂ E w)))
  have e : Function.Injective R := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,y,z⟩ hz
    have r : (x:E) + ((y:E) + z • w) ∈ Kᗮᗮ := orthogonalProjection_eq_zero_iff.mp hz
    rw [orthogonal_orthogonal] at r
    have a := (A.mem_orthogonal _).mp (ab y.prop) _ x.prop
    have b := (A.mem_orthogonal _).mp (Aᗮ.smul_mem z wa) _ x.prop
    have d := (B.mem_orthogonal _).mp (Bᗮ.smul_mem z wb) _ y.prop
    have zw : ‖L (z • w)‖ ≤ c*‖z • w‖ := by
      rw [map_smul,norm_smul,norm_smul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left bad.le (norm_nonneg _)
    obtain ⟨i,j,k⟩ := three_zero hc a b d (la _ x.prop) (lb _ y.prop) zw (hi _ r)
    exact Prod.ext (Subtype.ext i) (Prod.ext (Subtype.ext j) ((smul_eq_zero.mp k).resolve_right hw))
  have r := (LinearMap.finrank_le_finrank_of_injective e).trans size
  rw [finrank_prod,finrank_prod,finrank_self,six,two] at r
  omega

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.orthogonal_three
#print axioms XuGap.MagneticGrid.three_zero
#print axioms XuGap.MagneticGrid.ninth_direction
