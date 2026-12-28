import Resolvent

/-!
# The exact second-difference test of the variational equation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {h : ℝ} {W : E →ₗ[ℂ] E} {u v : E}
variable {T : UnitaryStep E} {C G : ℝ}

def delta (T : UnitaryStep E) (v : E) := T v - v

theorem delta_reverse (T : UnitaryStep E) (u : E) :
    ‖delta T.symm u‖ = ‖delta T u‖ := by
  rw [delta,delta,← T.norm_map (T.symm u - u),map_sub,T.apply_symm_apply,norm_sub_rev]

theorem delta_inner (T : UnitaryStep E) (u v : E) :
    ⟪delta T.symm u,v⟫_ℂ = ⟪u,delta T v⟫_ℂ := by
  rw [delta,delta,inner_sub_left,inner_sub_right,T.symm.inner_map_eq_flip]
  rfl

theorem delta_sub (T : UnitaryStep E) (u v : E) :
    delta T (u-v) = delta T u - delta T v := by
  rw [delta,delta,delta,map_sub]
  abel

def commutePrice (W : E →ₗ[ℂ] E) (T : UnitaryStep E) (c : ℝ) : Prop :=
  ∀ u, ‖T (W u) - W (T u)‖ ≤ c*‖u‖

theorem commute_backward (a : commutePrice W T C) : commutePrice W T.symm C := by
  intro u
  rw [←T.norm_map (T.symm (W u) - _),map_sub,T.apply_symm_apply,norm_sub_rev]
  have q := a (T.symm u)
  rw [T.apply_symm_apply,T.symm.norm_map] at q
  exact q

theorem comm_delta (a : commutePrice W T C) (u : E) :
    ‖delta T (W u) - W (delta T u)‖ ≤ C*‖u‖ := by
  rw [delta,delta,map_sub,sub_sub_sub_cancel_right]
  exact a u

theorem inner_change (u v w : E) :
    ‖⟪u,w⟫_ℂ‖ ≤ ‖⟪v,w⟫_ℂ‖ + ‖u-v‖ * ‖w‖ := by
  have a := norm_inner_le_norm (𝕜:=ℂ) (u-v) w
  rw [inner_sub_left,norm_sub_rev] at a
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl a)

theorem delta_form (b : balancedAt h W u v) (a : commutePrice W T C) :
    ‖delta T (W v)‖^2 ≤ h^2*(‖delta T v‖*‖delta T (u-v)‖)
      + C*‖delta T v‖*‖W v‖ + C*‖v‖*‖delta T (W v)‖ := by
  have k := (inner_change (delta T (W v)) (W (delta T v)) (delta T (W v))).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (comm_delta a v) (norm_nonneg _)))
  rw [inner_square,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    ←delta_inner] at k
  have e := inner_change (delta T.symm (W (delta T v))) (W (delta T.symm (delta T v))) (W v)
  rw [b _,delta_inner T (delta T v) (u-v),norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at e
  exact k.trans (add_le_add (e.trans (add_le_add
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (comm_delta (commute_backward a) _) (norm_nonneg _)))) le_rfl)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.delta_reverse
#print axioms XuGap.MagneticGrid.delta_inner
#print axioms XuGap.MagneticGrid.delta_sub
#print axioms XuGap.MagneticGrid.commute_backward
#print axioms XuGap.MagneticGrid.comm_delta
#print axioms XuGap.MagneticGrid.inner_change
#print axioms XuGap.MagneticGrid.delta_form
