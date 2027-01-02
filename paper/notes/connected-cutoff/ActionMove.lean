import UnitSmear

namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory} (hw : IsWightman T)
include hw

theorem translate_field (a : Space) (l : Field) (f : 𝓢(Space,ℂ)) (x : T.domain) :
    hw.translate a (T.field l f x) =
      T.field l (SchwartzMap.compSubConstCLM ℂ a f) (hw.translate a x) := by
  apply Subtype.ext
  have h := hw.covariant a 1 l f (SchwartzMap.compSubConstCLM ℂ a f) x (hw.translate a x)
    (fun v => by simp [lorentz_identity]) rfl
  simp only [covariance_identity,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] at h
  exact h

theorem translate_bilinearFlux (a : Space) (w : ℂ) (α : Fin 2) (u : Bool)
    (f : 𝓢(Space,ℂ)) (x : T.domain) :
    hw.translate a (T.bilinearFlux w α u f x) =
      T.bilinearFlux w α u (SchwartzMap.compSubConstCLM ℂ a f) (hw.translate a x) := by
  unfold QuantumTheory.bilinearFlux
  split <;> simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_smul,map_sum,
    hw.translate_field,LinearMap.zero_apply,map_zero]

theorem actionDefect_add (z y w : ℂ) (α : Fin 2) (u : Bool) (f g b : 𝓢(Space,ℂ)) (x : T.domain) :
    T.actionDefect z y w α u (f+g) b x =
      T.actionDefect z y w α u f b x + T.actionDefect z y w α u g b x := by
  have hf (l : Field) (v : T.domain) :
      T.field l (f+g) v = T.field l f v + T.field l g v := by
    simpa only [one_smul] using hw.linear l 1 f g v
  have hF : T.bilinearFlux w α u (f+g) x = T.bilinearFlux w α u f x + T.bilinearFlux w α u g x := by
    unfold QuantumTheory.bilinearFlux
    split <;> simp only [LinearMap.sum_apply,LinearMap.smul_apply,hf,smul_add,
      Finset.sum_add_distrib,LinearMap.zero_apply,add_zero]
  simp only [QuantumTheory.actionDefect,LinearMap.sub_apply,LinearMap.comp_apply,hf,map_add,hF]
  abel

variable {Q : Fin 2 → T.domain →ₗ[ℂ] T.H} {z y : ℂ}
    (hc : ∀ a α x, T.poincare a 1 (Q α x) = Q α (hw.translate a x))
    (hq : ∀ α (ψ χ : T.domain),
      Tendsto (fun n => ⟪(ψ:T.H), T.currentReg z y (chargeSequence n) α χ⟫_ℂ)
        atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ))

include hc hq in
theorem actionDefect_shift (w : ℂ) (α : Fin 2) (u : Bool)
    (a : Space) (f : 𝓢(Space,ℂ))
    (h : ∀ ψ χ : T.domain, Tendsto (fun R => ⟪(ψ:T.H),
        (T.actionDefect z y w α u f (chargeSequence R) χ:T.H)⟫_ℂ) atTop (𝓝 0)) :
    ∀ ψ χ : T.domain, Tendsto (fun R => ⟪(ψ:T.H),
      (T.actionDefect z y w α u (SchwartzMap.compSubConstCLM ℂ a f)
        (chargeSequence R) χ:T.H)⟫_ℂ) atTop (𝓝 0) := by
  have hsurj : Function.Surjective (hw.translate a) := by
    intro v
    refine ⟨hw.translate (-a) v,Subtype.ext ?_⟩
    change T.poincare a 1 (T.poincare (-a) 1 v) = (v:T.H)
    rw [← hw.translation_add,add_neg_cancel,hw.poincare_one]
    rfl
  intro ψ χ
  obtain ⟨v,rfl⟩ := hsurj ψ
  obtain ⟨s,rfl⟩ := hsurj χ
  have hg : ∀ x, SchwartzMap.compSubConstCLM ℂ a (chargeConjugateProfile f) x =
      star (SchwartzMap.compSubConstCLM ℂ a f x) := fun _ => rfl
  have H := hw.actionDefect_limit hq w α u _ _ hg (hw.translate a v) (hw.translate a s)
  have he (x : T.domain) : (hw.translate a x:T.H) = T.poincare a 1 x := rfl
  rw [← hw.translate_field,← hw.translate_field,← hw.translate_bilinearFlux,
    ← hc,← hc,he,he,he,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map] at H
  have hz := tendsto_nhds_unique
    (hw.actionDefect_limit hq w α u f _ (chargeConjugateProfile_apply f) v s) (h v s)
  rw [hz] at H
  exact H

end
end Paper.IsWightman
