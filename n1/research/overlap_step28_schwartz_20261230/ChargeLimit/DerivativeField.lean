import ChargeLimit.SchwartzShift
import ChargeLimit.WeakOrbit

/-! Derivative rule on a single insertion, with the derivative vector
still on the polynomial domain. The adjoint moves the unbounded field
off the difference quotient. -/
noncomputable section
open Paper MeasureTheory
open scoped InnerProductSpace
namespace ChargeLimit.Physical

lemma mirror_partial (f : Test) (μ : Fin 4) :
    mirror (partialTest f μ) = partialTest (mirror f) μ := by
  apply SchwartzMap.ext
  intro x
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    ((f.smooth 1).differentiable (by simp) x).hasFDerivAt
  have he : ⇑(mirror f) = Complex.conjCLE.toContinuousLinearMap ∘ ⇑f := rfl
  rw [partial_eq,he,h.fderiv]
  rfl

lemma mirror_forward (f : Test) (μ : Fin 4) (s : ℝ) :
    mirror (forward f μ s) = forward (mirror f) μ s := rfl

variable {T : QuantumTheory} (V : Kinematics T) (t : Tempered T)
include V t

theorem dagger_derivative (l : Paper.Field) (f : Test) (μ : Fin 4) (u : T.domain) :
    HasDerivAt (fun r => (dagger T l (forward f μ r) u:T.H))
      (-(dagger T l (partialTest f μ) u:T.H)) 0 := by
  simp only [dagger,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul,
    mirror_partial,mirror_forward,← Finset.sum_neg_distrib,← smul_neg]
  apply HasDerivAt.fun_sum
  intro j _
  exact (forward_derivative (fieldCLM V t j u) (mirror f) μ).const_smul _

theorem field_weak (l : Paper.Field) (f : Test) (μ : Fin 4) {v w : T.domain}
    (h : HasDerivAt (orbit T μ v) (w:T.H) 0) :
    WeakOrbit T μ (T.field l f v) (T.field l f w - T.field l (partialTest f μ) v:T.domain) := by
  intro u
  have hd := (dagger_derivative V t l f μ u).inner ℂ h
  have he (s : ℝ) :
      ⟪(dagger T l (forward f μ s) u:T.H),orbit T μ v s⟫_ℂ =
        ⟪(u:T.H),orbit T μ (T.field l f v) s⟫_ℂ := by
    let x := s • EuclideanSpace.single μ (1:ℝ)
    change ⟪(dagger T l (shiftBy x f) u:T.H),(act V x 1 v:T.H)⟫_ℂ =
      ⟪(u:T.H),(act V x 1 (T.field l f v):T.H)⟫_ℂ
    rw [shift_field,field_adj V l (shiftBy x f)]
  simp_rw [he,forward_zero,orbit_at_zero V,inner_neg_left,field_adj V l f u w,
    field_adj V l (partialTest f μ) u v] at hd
  rw [Submodule.coe_sub,inner_sub_right,sub_eq_add_neg]
  exact hd

end ChargeLimit.Physical
