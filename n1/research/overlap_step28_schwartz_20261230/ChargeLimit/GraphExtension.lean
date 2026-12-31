import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Complex.Basic

/-! A graph on a set of samples need not be a function. A single
seminorm estimate on finite combinations enforces compatibility
and supplies the continuous linear extension. -/
noncomputable section
namespace ChargeLimit.Reconstruction
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

def Controlled (R : Set (E × ℂ)) : Prop :=
  ∃ p : Seminorm ℂ E, Continuous p ∧ ∀ z ∈ Submodule.span ℂ R, ‖z.2‖ ≤ p z.1

variable [PolynormableSpace ℂ E] {R : Set (E × ℂ)}

theorem extend_bound {p : Seminorm ℂ E} (hp : Continuous p)
    (hb : ∀ z ∈ Submodule.span ℂ R, ‖z.2‖ ≤ p z.1) :
    ∃ F : E →L[ℂ] ℂ, (∀ x, ‖F x‖ ≤ p x) ∧ ∀ z ∈ R, F z.1 = z.2 := by
  let S := Submodule.span ℂ R
  let A := (LinearMap.fst ℂ E ℂ).domRestrict S
  let B := (LinearMap.snd ℂ E ℂ).domRestrict S
  have hz (z : S) : ‖B z‖ ≤ p (A z) := hb _ z.property
  have hi : Function.Injective A := by
    intro u v he
    have hh := hz (u-v)
    rw [map_sub,map_sub,he,sub_self,map_zero] at hh
    exact Subtype.ext (Prod.ext he (sub_eq_zero.mp (norm_le_zero_iff.mp hh)))
  let e := LinearEquiv.ofInjective A hi
  let f := B.comp e.symm.toLinearMap
  have hf : ∀ y : A.range, ‖f y‖ ≤ p y := by
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    simpa only [f,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
      using! hz z
  obtain ⟨F,hF,hc⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm _ f hp hf
  refine ⟨F,hc,fun z h => ?_⟩
  let v : S := ⟨z,Submodule.subset_span h⟩
  have he := hF (e v)
  rw [show f (e v) = B v from congrArg B (e.symm_apply_apply v)] at he
  exact he

theorem Controlled.extend (h : Controlled R) :
    ∃ F : E →L[ℂ] ℂ, ∀ z ∈ R, F z.1 = z.2 := by
  obtain ⟨p,hp,hb⟩ := h
  obtain ⟨F,_,hF⟩ := extend_bound hp hb
  exact ⟨F,hF⟩

theorem controlled_iff :
    Controlled R ↔ ∃ F : E →L[ℂ] ℂ, ∀ z ∈ R, F z.1 = z.2 := by
  refine ⟨Controlled.extend,?_⟩
  rintro ⟨F,hF⟩
  refine ⟨F.toLinearMap.toSeminorm,F.continuous.norm,fun z hz => ?_⟩
  have he : F z.1 = z.2 := by
    induction hz using Submodule.span_induction with
    | mem v hv => exact hF v hv
    | zero => exact map_zero F
    | add u v _ _ hu hv => simp only [Prod.fst_add,Prod.snd_add,map_add,hu,hv]
    | smul t u _ hu => simp only [Prod.smul_fst,Prod.smul_snd,map_smul,hu]
  change ‖z.2‖ ≤ ‖F z.1‖
  rw [he]

end ChargeLimit.Reconstruction
