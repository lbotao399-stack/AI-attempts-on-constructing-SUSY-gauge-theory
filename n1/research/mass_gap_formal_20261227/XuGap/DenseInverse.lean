import XuGap.GradedNet

/-!
# Resolvents on a dense invariant subspace, Xu D.2

Extend the inverse on the range isometrically embedded in the Hilbert
space. The embedding of the initial domain need not have closed range.
-/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace XuGap
variable {H E : Type*} [NormedAddCommGroup H] [NormedAddCommGroup E]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ E]

def shifted (T : Module.End ℂ E) (t : ℝ) : Module.End ℂ E :=
  1 + ((t : ℂ) * Complex.I) • T

theorem shifted_apply (T : Module.End ℂ E) (t : ℝ) (x : E) :
    shifted T t x = x + ((t : ℂ) * Complex.I) • T x := rfl

theorem shifted_pair {T : Module.End ℂ E} (h : T.IsSymmetric) (t : ℝ) (x y : E) :
    ⟪shifted T t x,y⟫_ℂ = ⟪x,shifted T (-t) y⟫_ℂ := by
  rw [shifted_apply,shifted_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,h x y]
  simp

theorem shifted_re {T : Module.End ℂ E} (h : T.IsSymmetric) (t : ℝ) (x : E) :
    (⟪x,shifted T t x⟫_ℂ).re = ‖x‖^2 := by
  have hi := congrArg Complex.im ((inner_conj_symm (𝕜 := ℂ) x (T x)).trans
    (h x x).symm)
  simp only [Complex.conj_im] at hi
  rw [shifted_apply,inner_add_right,inner_smul_right,Complex.add_re]
  have hs : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hz : (⟪x,T x⟫_ℂ).im = 0 := by rw [← h x x]; linarith
  simp [Complex.mul_re,Complex.mul_im,hz,hs]

theorem shifted_lower {T : Module.End ℂ E} (h : T.IsSymmetric) (t : ℝ) (x : E) :
    ‖x‖ ≤ ‖shifted T t x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  rw [← sq,← shifted_re h t x]
  exact re_inner_le_norm (𝕜 := ℂ) x (shifted T t x)

variable [CompleteSpace H]

theorem dense_inverse (A V : E →ₗ[ℂ] H) (lower : ∀ x, ‖x‖ ≤ ‖A x‖)
    (hv : ∀ x, ‖V x‖ ≤ ‖x‖) (hd : DenseRange A) :
    ∃ R : H →L[ℂ] H, (∀ x, R (A x) = V x) ∧ ∀ y, ‖R y‖ ≤ ‖y‖ := by
  have hi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have e := lower x
    rw [hx,norm_zero] at e
    exact norm_eq_zero.mp (le_antisymm e (norm_nonneg x))
  let e := LinearEquiv.ofInjective A hi
  let f := V.comp e.symm.toLinearMap
  have hf : ∀ x, ‖f x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    exact (hv (e.symm x)).trans ((lower _).trans_eq
      (congrArg norm (LinearEquiv.ofInjective_symm_apply A x)))
  have dr : DenseRange (LinearMap.range A).subtypeL := by
    apply hd.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨e x,rfl⟩
  have hu : IsUniformInducing (LinearMap.range A).subtypeL :=
    isUniformEmbedding_subtype_val.isUniformInducing
  let R : H →L[ℂ] H := (f.mkContinuous 1 hf).extend (LinearMap.range A).subtypeL dr hu
  have hr : ∀ x, R (A x) = V x := by
    intro x
    refine (extend_eq _ _ dr hu (e x)).trans ?_
    change V (e.symm (e x)) = V x
    rw [e.symm_apply_apply]
  refine ⟨R,hr,fun y => hd.induction_on y (isClosed_le R.continuous.norm continuous_norm) ?_⟩
  intro x
  rw [hr]
  exact (hv x).trans (lower x)

theorem bounded_shift_surjective (T : H →L[ℂ] H)
    (ht : T.toLinearMap.IsSymmetric) (t : ℝ) :
    Function.Surjective (shifted T.toLinearMap t) := by
  let A := shifted T.toLinearMap t
  have hd : DenseRange A := by
    change Dense ((LinearMap.range A : Submodule ℂ H) : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
    intro x hx
    have hz := (Submodule.mem_orthogonal _ x).mp hx (A x) ⟨x,rfl⟩
    have h := shifted_re ht t x
    change (⟪x,A x⟫_ℂ).re = _ at h
    rw [inner_eq_zero_symm.mp hz,Complex.zero_re] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  obtain ⟨R,hr,_⟩ := dense_inverse A LinearMap.id (shifted_lower ht t) (fun _ => le_rfl) hd
  have hc : Continuous A := continuous_id.add (continuous_const.smul T.continuous)
  intro y
  refine ⟨R y, hd.induction_on (p := fun z => A (R z) = z) y
    (isClosed_eq (hc.comp R.continuous) continuous_id) ?_⟩
  intro x
  rw [hr]
  rfl

#print axioms XuGap.shifted_apply
#print axioms XuGap.shifted_pair
#print axioms XuGap.shifted_re
#print axioms XuGap.shifted_lower
#print axioms XuGap.dense_inverse
#print axioms XuGap.bounded_shift_surjective

end XuGap
