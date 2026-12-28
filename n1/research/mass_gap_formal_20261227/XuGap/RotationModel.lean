import XuGap.BoostAxes

/-!
# The space of proper rotations and the two-reflection chart
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap Pointwise
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}

def rotations : Set (Spatial →L[ℝ] Spatial) :=
  {T | (∀ p, ‖T p‖ = ‖p‖) ∧ T.det = 1}

theorem rotations_closed : IsClosed rotations := by
  have he : rotations = (⋂ p : Spatial, {T : Spatial →L[ℝ] Spatial | ‖T p‖ = ‖p‖}) ∩
      {T | T.det = 1} := by
    ext T
    simp only [rotations,mem_setOf_eq,mem_inter_iff,mem_iInter]
  rw [he]
  exact (isClosed_iInter fun p => isClosed_eq (continuous_id.clm_apply continuous_const).norm
    continuous_const).inter (isClosed_eq ContinuousLinearMap.continuous_det continuous_const)

def rotationEquiv (T : rotations) : Spatial ≃ₗᵢ[ℝ] Spatial :=
  (show Spatial →ₗᵢ[ℝ] Spatial from ⟨T.val.toLinearMap,T.property.1⟩).toLinearIsometryEquiv rfl

theorem rotationEquiv_apply (T : rotations) (p : Spatial) : rotationEquiv T p = T.val p := rfl

theorem rotationEquiv_det (T : rotations) : (rotationEquiv T).toLinearEquiv.det = 1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  exact T.property.2

def asRotation (R : Spatial ≃ₗᵢ[ℝ] Spatial) (h : R.toLinearEquiv.det = 1) : rotations :=
  ⟨R.toContinuousLinearEquiv.toContinuousLinearMap,R.norm_map,by
    change LinearMap.det R.toLinearEquiv.toLinearMap = 1
    rw [← LinearEquiv.coe_det,h,Units.val_one]⟩

theorem capTurn_det (u v : ℝ) : (capTurn u v).toLinearEquiv.det = 1 := by
  have hn : -pole-capAxis u v ≠ 0 := by
    intro h
    have hz := congrArg (fun p : Spatial => p 2) h
    change -(pole 2) - Real.sqrt (1-u^2-v^2) = 0 at hz
    rw [show pole 2 = 1 by simp [pole]] at hz
    linarith [Real.sqrt_nonneg (1-u^2-v^2)]
  have hp : pole ≠ 0 := norm_ne_zero_iff.mp (by rw [pole_norm]; norm_num)
  rw [capTurn,LinearIsometryEquiv.toLinearEquiv_trans,LinearEquiv.det_trans,
    Submodule.linearEquiv_det_reflection,Submodule.linearEquiv_det_reflection,
    Submodule.orthogonal_orthogonal,Submodule.orthogonal_orthogonal,
    finrank_span_singleton hn,finrank_span_singleton hp]
  simp

theorem capTurn_inv_det (u v : ℝ) : (capTurn u v).symm.toLinearEquiv.det = 1 := by
  rw [← LinearIsometryEquiv.toLinearEquiv_symm,LinearEquiv.det_symm,map_inv,capTurn_det,inv_one]

theorem capTurn_inv_zero (p : Spatial) : (capTurn 0 0).symm p = p := by
  rw [← (capTurn 0 0).injective.eq_iff,LinearIsometryEquiv.apply_symm_apply,capTurn_zero]

theorem capTurn_inv_cont (p : Spatial) :
    ContinuousAt (fun a : ℝ × ℝ => (capTurn a.1 a.2).symm p) (0,0) := by
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (capTurn_cont p) ε hε] with a ha
  rw [capTurn_inv_zero,← (capTurn a.1 a.2).dist_map,LinearIsometryEquiv.apply_symm_apply,dist_comm]
  rwa [capTurn_zero] at ha

#print axioms XuGap.rotations_closed
#print axioms XuGap.rotationEquiv_apply
#print axioms XuGap.rotationEquiv_det
#print axioms XuGap.capTurn_det
#print axioms XuGap.capTurn_inv_det
#print axioms XuGap.capTurn_inv_zero
#print axioms XuGap.capTurn_inv_cont

end XuGap
