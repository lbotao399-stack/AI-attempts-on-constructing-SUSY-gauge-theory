import SelfAdjointGenerator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Nonnegative actual energy, exact characterization of the unbounded
generator's domain as all vectors with a genuine strong right time
derivative, and covariance for the same reconstructed bounded flow. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace Interval ComplexConjugate
open Filter Set MeasureTheory Paper.CanonicalOS
namespace Step19Prep.Generator
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

theorem eOrbit_inner_symm (x y : S.H) (t : ℝ) :
    inner ℂ (eOrbit F x t) y=inner ℂ x (eOrbit F y t) := by
  unfold eOrbit
  rw [←ContinuousLinearMap.adjoint_inner_right,F.time_adjoint]

/-- A strong right derivative on any vector identifies it in the actual
adjoint domain by differentiation against dense generator-domain vectors.
Selfadjointness then gives the domain equality, not just inclusion. -/
theorem domain_of_right_derivative (v z : S.H)
    (hz : HasDerivWithinAt (eOrbit F v) z (Ici 0) 0) :
    ∃ x : (generator F).domain,(x:S.H)=v ∧ generator F x= -z := by
  let H := generator F
  have hadj : v∈H.adjoint.domain := by
    apply LinearPMap.mem_adjoint_domain_of_exists
    refine ⟨-z,?_⟩
    intro x
    have h1 := HasDerivWithinAt.inner ℂ
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) v) (generator_hasDerivWithinAt F x)
    have h2 := HasDerivWithinAt.inner ℂ hz
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) (x:S.H))
    simp only [inner_zero_left,inner_zero_right,zero_add,add_zero,inner_neg_right] at h1 h2
    have he : (fun t=>inner ℂ v (eOrbit F (x:S.H) t))=
        (fun t=>inner ℂ (eOrbit F v t) (x:S.H)) :=
      funext fun t=>(eOrbit_inner_symm F v (x:S.H) t).symm
    rw [he] at h1
    have hU := uniqueDiffWithinAt_Ici (0:ℝ)
    have h := (h1.derivWithin hU).symm.trans (h2.derivWithin hU)
    rw [inner_neg_left,←h,neg_neg]
  have hv : v∈H.domain := by
    change v∈(generator F).domain
    rw [←generator_adjoint_eq F]
    exact hadj
  let x : H.domain := ⟨v,hv⟩
  have hd := generator_hasDerivWithinAt F x
  change HasDerivWithinAt (eOrbit F v) (-H x) (Ici 0) 0 at hd
  have he := (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hz.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact ⟨x,rfl,by rw [←he,neg_neg]⟩

theorem domain_iff_right_derivative (v : S.H) :
    v∈(generator F).domain ↔ ∃ z : S.H,HasDerivWithinAt (eOrbit F v) z (Ici 0) 0 := by
  constructor
  · intro h
    exact ⟨_,generator_hasDerivWithinAt F ⟨v,h⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx,_⟩ := domain_of_right_derivative F v z hz
    rw [←hx]
    exact x.property

/-- Norm contraction bounds the real part of the diagonal matrix
element by its zero-time value. Only this actual E(t) is used. -/
theorem innerOrbit_le_self (v : S.H) (t : ℝ) :
    (inner ℂ v (eOrbit F v t)).re ≤ (inner ℂ v v).re := by
  calc
    _ ≤ ‖inner ℂ v (eOrbit F v t)‖ := Complex.re_le_norm _
    _ ≤ ‖v‖*‖eOrbit F v t‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖*‖v‖ := mul_le_mul_of_nonneg_left (eOrbit_contract F v t) (norm_nonneg _)
    _ = _ := by simp [inner_self_eq_norm_sq_to_K,pow_two,Complex.mul_re]

/-- Nonnegative generator quadratic form, from the negative
right derivative of the diagonal matrix element. -/
theorem generator_nonneg (x : (generator F).domain) :
    0≤(inner ℂ (x:S.H) (generator F x)).re := by
  let v : S.H := x
  letI : InnerProductSpace ℝ S.H := InnerProductSpace.rclikeToReal ℂ S.H
  let f : ℝ→ℝ := fun t=>(inner ℂ v (eOrbit F v t)).re
  have hd := generator_hasDerivWithinAt F x
  have hi := HasDerivWithinAt.inner ℝ (hasDerivWithinAt_const (0:ℝ) (Ici 0) v) hd
  have hD : HasDerivWithinAt f (-(inner ℂ v (generator F x)).re) (Ici 0) 0 := by
    simpa [f,real_inner_eq_re_inner ℂ,inner_neg_right] using hi
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hD
  rw [Ici_sdiff_left] at ht
  have hneg : -(inner ℂ v (generator F x)).re≤0 := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0<t := ht
    rw [slope_def_field]
    apply div_nonpos_of_nonpos_of_nonneg
    · apply sub_nonpos.mpr
      change (inner ℂ v (eOrbit F v t)).re≤(inner ℂ v (eOrbit F v 0)).re
      rw [eOrbit_zero]
      exact innerOrbit_le_self F v t
    · linarith
  exact neg_nonpos.mp hneg

/-- The actual normalized vacuum vector in the old completed carrier
is in the generator domain and has energy zero, whenever the actual
time flow fixes it. -/
theorem fixed_vector_generator_zero (v : S.H) (hv : ∀t : ℝ≥0,F.E t v=v) :
    ∃ x : (generator F).domain,(x:S.H)=v ∧ generator F x=0 := by
  have h : eOrbit F v=fun _=>v := funext fun t=>hv t.toNNReal
  have hz : HasDerivWithinAt (eOrbit F v) (0:S.H) (Ici 0) 0 := by
    rw [h]
    exact hasDerivWithinAt_const (0:ℝ) (Ici 0) v
  simpa using domain_of_right_derivative F v 0 hz

theorem generator_time_domain (t : ℝ≥0) (x : (generator F).domain) :
    ∃y : (generator F).domain,(y:S.H)=F.E t (x:S.H) ∧
      generator F y=F.E t (generator F x) := by
  have hd := generator_hasDerivWithinAt F x
  have hD := ((F.E t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have he : (fun r=>F.E t (eOrbit F (x:S.H) r))=eOrbit F (F.E t (x:S.H)) := by
    funext r
    unfold eOrbit
    rw [←ContinuousLinearMap.comp_apply,←F.time_add,add_comm t r.toNNReal,F.time_add,
      ContinuousLinearMap.comp_apply]
  have hh : HasDerivWithinAt (eOrbit F (F.E t (x:S.H))) (-(F.E t (generator F x))) (Ici 0) 0 := by
    simpa [Function.comp_def,he,map_neg] using hD
  simpa using domain_of_right_derivative F _ _ hh

theorem generator_space_domain (v : V) (x : (generator F).domain) :
    ∃y : (generator F).domain,(y:S.H)=F.U v (x:S.H) ∧
      generator F y=F.U v (generator F x) := by
  have hd := generator_hasDerivWithinAt F x
  have hD := ((F.U v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have he : (fun r=>F.U v (eOrbit F (x:S.H) r))=eOrbit F (F.U v (x:S.H)) := by
    funext r
    unfold eOrbit
    rw [←ContinuousLinearMap.comp_apply,←F.commute,ContinuousLinearMap.comp_apply]
  have hh : HasDerivWithinAt (eOrbit F (F.U v (x:S.H))) (-(F.U v (generator F x))) (Ici 0) 0 := by
    simpa [Function.comp_def,he,map_neg] using hD
  simpa using domain_of_right_derivative F _ _ hh

end Step19Prep.Generator
