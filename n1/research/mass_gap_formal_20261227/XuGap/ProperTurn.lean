import XuGap.CapTurn

/-!
# The cap family consists of proper rotations on the entire parameter plane
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap


theorem cap_normal_nonzero (u b : ℝ) : -pole - capAxis u b ≠ 0 := by
  intro e
  have a := congrArg (fun x : Spatial => x 2) e
  change -(pole 2) - Real.sqrt (1-u^2-b^2) = 0 at a
  rw [show pole 2 = 1 by simp [pole,EuclideanSpace.single_apply]] at a
  linarith [Real.sqrt_nonneg (1-u^2-b^2)]

theorem plane_det {u : Spatial} (h : u ≠ 0) :
    (Submodule.span ℝ {u})ᗮ.reflection.toLinearEquiv.det = -1 := by
  rw [Submodule.linearEquiv_det_reflection,Submodule.orthogonal_orthogonal,
    finrank_span_singleton h,pow_one]

theorem capTurn_proper (u b : ℝ) : (capTurn u b).toLinearEquiv.det = 1 := by
  have hp : pole ≠ 0 := norm_ne_zero_iff.mp (by rw [pole_norm]; norm_num)
  change LinearEquiv.det ((Submodule.span ℝ {pole})ᗮ.reflection.toLinearEquiv.trans
    (Submodule.span ℝ {-pole-capAxis u b})ᗮ.reflection.toLinearEquiv) = _
  rw [LinearEquiv.det_trans,plane_det hp,plane_det (cap_normal_nonzero u b)]
  simp

theorem capTurn_symm_det (u b : ℝ) : (capTurn u b).symm.toLinearEquiv.det = 1 := by
  change LinearEquiv.det (capTurn u b).toLinearEquiv.symm = _
  rw [LinearEquiv.det_symm, map_inv, capTurn_proper, inv_one]

theorem capTurn_symm_zero (p : Spatial) : (capTurn 0 0).symm p = p := by
  apply (capTurn 0 0).injective
  rw [LinearIsometryEquiv.apply_symm_apply, capTurn_zero]

theorem capTurn_symm_cont (p : Spatial) :
    Continuous (fun a : ℝ × ℝ => (capTurn a.1 a.2).symm p) := by
  let b := fun a : ℝ × ℝ => -pole-capAxis a.1 a.2
  have hb : Continuous b := continuous_const.sub capAxis_cont
  simp only [capTurn, LinearIsometryEquiv.symm_trans, Submodule.reflection_symm,
    LinearIsometryEquiv.trans_apply]
  apply (Submodule.span ℝ {pole})ᗮ.reflection.continuous.comp
  change Continuous (fun a => (Submodule.span ℝ {b a})ᗮ.reflection p)
  simp_rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  change Continuous (fun a => -((2:ℕ) • ((⟪b a,p⟫_ℝ / ‖b a‖^2) • b a) - p))
  have hn : ∀ a, ‖b a‖^2 ≠ 0 :=
    fun a => pow_ne_zero 2 (norm_ne_zero_iff.mpr (cap_normal_nonzero a.1 a.2))
  exact (((((hb.inner continuous_const).div (hb.norm.pow 2) hn).smul hb).const_smul
    (2:ℕ)).sub continuous_const).neg

#print axioms XuGap.cap_normal_nonzero
#print axioms XuGap.plane_det
#print axioms XuGap.capTurn_proper
#print axioms XuGap.capTurn_symm_det
#print axioms XuGap.capTurn_symm_zero
#print axioms XuGap.capTurn_symm_cont

end XuGap
