import ChargeLimit.ComplexMeasure
import ChargeLimit.JointAlgebra

/-! The probability measure representing one vector state and
the exact second moment of each character reading. -/
noncomputable section
open MeasureTheory WeakDual
open scoped InnerProductSpace
namespace ChargeLimit.Spectral.Joint
variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : Joint ι H) (x : H)

def vectorForm : R.algebra →ₗ[ℂ] ℂ where
  toFun b := ⟪x,b.val x⟫_ℂ
  map_add' b c := inner_add_right x (b.val x) (c.val x)
  map_smul' z b := inner_smul_right x (b.val x) z

lemma vector_star (a : R.algebra) : R.vectorForm x (star a) = star (R.vectorForm x a) := by
  change ⟪x,star a.val x⟫_ℂ = star ⟪x,a.val x⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

lemma vector_square (a : R.algebra) :
    (R.vectorForm x (star a * a)).re = ‖a.val x‖^2 := by
  change RCLike.re ⟪x,star a.val (a.val x)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq]

def functionState : C(R.Point,ℂ) →ₗ[ℂ] ℂ :=
  (R.vectorForm x).comp (gelfandStarTransform R.algebra).symm.toAlgEquiv.toLinearMap

lemma functionState_pos (f : C(R.Point,ℂ)) : 0 ≤ (R.functionState x (star f * f)).re := by
  change 0 ≤ (R.vectorForm x ((gelfandStarTransform R.algebra).symm (star f * f))).re
  rw [map_mul,map_star,vector_square]
  exact sq_nonneg _

lemma functionState_star (f : C(R.Point,ℂ)) :
    R.functionState x (star f) = star (R.functionState x f) := by
  change R.vectorForm x ((gelfandStarTransform R.algebra).symm (star f)) = _
  rw [map_star,vector_star]
  rfl

variable [MeasurableSpace R.Point] [BorelSpace R.Point]

def measure : Measure R.Point :=
  lawOf (R.functionState x) (R.functionState_pos x)

instance : IsFiniteMeasure (R.measure x) := by unfold measure; infer_instance

lemma probability (hu : ‖x‖ = 1) : IsProbabilityMeasure (R.measure x) := by
  apply lawOf_probability
  change R.vectorForm x ((gelfandStarTransform R.algebra).symm 1) = 1
  rw [map_one]
  change ⟪x,x⟫_ℂ = 1
  simp [inner_self_eq_norm_sq_to_K,hu]

omit [MeasurableSpace R.Point] [BorelSpace R.Point] in
lemma continuous (a : R.algebra) : Continuous (fun φ : R.Point => φ a) :=
  (gelfandStarTransform R.algebra a).continuous

lemma integrable (a : R.algebra) : Integrable (fun φ => φ a) (R.measure x) :=
  (R.continuous a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral (a : R.algebra) : (∫ φ, φ a ∂(R.measure x)) = ⟪x,a.val x⟫_ℂ := by
  have h := lawOf_complex (R.functionState x) (R.functionState_pos x)
    (R.functionState_star x) (gelfandStarTransform R.algebra a)
  have he : R.functionState x (gelfandStarTransform R.algebra a) = ⟪x,a.val x⟫_ℂ :=
    congrArg (R.vectorForm x) ((gelfandStarTransform R.algebra).symm_apply_apply a)
  exact h.trans he

theorem square (a : R.algebra) :
    (∫ φ, ‖φ a‖^2 ∂(R.measure x)) = ‖a.val x‖^2 := by
  rw [← R.vector_square x a]
  have he : R.vectorForm x (star a * a) = ∫ φ, φ (star a * a) ∂(R.measure x) :=
    (R.integral x _).symm
  rw [he]
  refine Eq.trans ?_ (integral_re (R.integrable x (star a * a)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
  change ‖φ a‖^2 = (φ (star a * a)).re
  rw [map_mul,map_star,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

end ChargeLimit.Spectral.Joint
