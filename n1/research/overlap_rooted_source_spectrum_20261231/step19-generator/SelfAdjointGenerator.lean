import FlowDerivative

/-! Actual unbounded Euclidean time generator on the SAME completed
OS Hilbert. Domain is the range of the finite weighted average.
Symmetry plus onto H+I proves genuine Mathlib LinearPMap selfadjointness,
rather than merely symmetry or closability. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace Interval ComplexConjugate
open Filter Set MeasureTheory Paper.CanonicalOS
namespace Step19Prep.Generator
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

def domain : Submodule ℂ S.H := LinearMap.range (average F).toLinearMap

theorem domain_dense : Dense (domain F : Set S.H) := by
  have hk : (average F).ker=⊥ := LinearMap.ker_eq_bot.mpr (average_injective F)
  have ho : (domain F)ᗮ=⊥ := by
    change (average F).rangeᗮ=⊥
    rw [ContinuousLinearMap.orthogonal_range,average_adjoint,hk]
  have hc : (domain F).topologicalClosure=⊤ := by
    rw [←Submodule.orthogonal_orthogonal_eq_closure,ho]
    simp
  apply dense_iff_closure_eq.mpr
  rw [←Submodule.topologicalClosure_coe,hc]
  simp

/-- No extra Hilbert carrier: this is the exact operator range of A. -/
def domainEquiv : S.H ≃ₗ[ℂ] domain F :=
  LinearEquiv.ofInjective (average F).toLinearMap (average_injective F)

theorem domainEquiv_apply (x : S.H) : (domainEquiv F x : S.H)=average F x := rfl

/-- Euclidean energy H = − right derivative of E(t), on range A. -/
def generator : S.H →ₗ.[ℂ] S.H where
  domain := domain F
  toFun := ((edge F-average F).toLinearMap).comp (domainEquiv F).symm.toLinearMap

theorem generator_apply_average (x : S.H) :
    generator F (domainEquiv F x)=edge F x-average F x := by
  change ((edge F-average F).toLinearMap.comp (domainEquiv F).symm.toLinearMap) (domainEquiv F x)=_
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

theorem generator_hasDerivWithinAt (x : (generator F).domain) :
    HasDerivWithinAt (eOrbit F (x : S.H)) (-(generator F x)) (Ici 0) 0 := by
  obtain ⟨z,rfl⟩ := (domainEquiv F).surjective x
  rw [domainEquiv_apply,generator_apply_average,neg_sub]
  exact average_hasDerivWithinAt F z

theorem edge_inner_symm (x y : S.H) : inner ℂ (edge F x) y=inner ℂ x (edge F y) := by
  rw [edge_apply,edge_apply,inner_sub_left,inner_sub_right,←weightedOrbit_at_one F x,
    ←weightedOrbit_at_one F y,weightedOrbit_inner_symm]

theorem edge_average_comm (x : S.H) : edge F (average F x)=average F (edge F x) := by
  simp only [edge_apply,map_sub,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,average_time_comm]

theorem generator_symmetric : (generator F).IsFormalAdjoint (generator F) := by
  intro x y
  obtain ⟨a,rfl⟩ := (domainEquiv F).surjective x
  obtain ⟨b,rfl⟩ := (domainEquiv F).surjective y
  rw [generator_apply_average,generator_apply_average,domainEquiv_apply,domainEquiv_apply,
    inner_sub_left,inner_sub_right,edge_inner_symm,edge_average_comm,←average_inner_symm F a (edge F b)]

/-- (H+1)A x = B x, where B has a bounded inverse by the strict
operator-norm bound exp(-1)<1. Thus H+1 is onto the actual Hilbert. -/
theorem generator_add_one_surjective (v : S.H) :
    ∃ x : (generator F).domain,generator F x+(x:S.H)=v := by
  obtain ⟨z,hz⟩ := edge_surjective F v
  exact ⟨domainEquiv F z,by rw [generator_apply_average,domainEquiv_apply,sub_add_cancel,hz]⟩

/-- Actual adjoint domain equality by the onto H+1 argument. A
deficiency vector orthogonal to the entire Hilbert vanishes;
no essential-selfadjointness theorem on an unspecified domain. -/
theorem generator_adjoint_eq : (generator F).adjoint=generator F := by
  let H := generator F
  have hd : Dense (H.domain : Set S.H) := domain_dense F
  have hs : H.IsFormalAdjoint H := generator_symmetric F
  have had : H.adjoint.IsFormalAdjoint H := LinearPMap.adjoint_isFormalAdjoint hd
  have hl : H≤H.adjoint := hs.le_adjoint hd
  have hfound (z : H.adjoint.domain) : ∃x : H.domain,(z:S.H)=x ∧ H.adjoint z=H x := by
    obtain ⟨x,hx⟩ := generator_add_one_surjective F (H.adjoint z+(z:S.H))
    have he (v : H.domain) : inner ℂ ((z:S.H)-(x:S.H)) (H v+(v:S.H))=0 := by
      rw [inner_sub_left,inner_add_right,inner_add_right,←had z v,←hs x v,
        ←inner_add_left,←inner_add_left,hx,sub_self]
    obtain ⟨v,hv⟩ := generator_add_one_surjective F ((z:S.H)-(x:S.H))
    have hzero := he v
    rw [hv] at hzero
    have hxz : (z:S.H)=(x:S.H) := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    have hh : H.adjoint z=H x := by
      rw [hxz] at hx
      exact (add_right_cancel hx).symm
    exact ⟨x,hxz,hh⟩
  apply le_antisymm _ hl
  constructor
  · intro z hz
    obtain ⟨x,hx,_⟩ := hfound ⟨z,hz⟩
    change z=(x:S.H) at hx
    rw [hx]
    exact x.property
  · intro z y hzy
    obtain ⟨x,hx,hh⟩ := hfound z
    have he : x=y := Subtype.ext (hx.symm.trans hzy)
    exact hh.trans (congrArg H he)

/-- Kernel-checked unbounded Mathlib selfadjointness, on exactly the
range-of-average domain. -/
theorem generator_selfAdjoint : IsSelfAdjoint (generator F) :=
  LinearPMap.isSelfAdjoint_def.mpr (generator_adjoint_eq F)

theorem generator_closed : (generator F).IsClosed :=
  (generator_selfAdjoint F).isClosed

end Step19Prep.Generator
