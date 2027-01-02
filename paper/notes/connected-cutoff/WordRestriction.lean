import Paper.Target

/-! Restrict the common field domain to finite linear combinations
of Schwartz words on the vacuum. This construction is defined even
on exceptional sectors lacking a Wightman proof. -/
namespace Paper.QuantumTheory
open scoped SchwartzMap InnerProductSpace
noncomputable section
variable (T : QuantumTheory)

def schwartzWordSpan : Submodule ℂ T.domain :=
  Submodule.span ℂ {x : T.domain | ∃ Ω : T.domain, (Ω:T.H) = T.vacuum ∧
    ∃ w, x = T.word w Ω}

theorem schwartzWordSpan_eq (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) :
    T.schwartzWordSpan = Submodule.span ℂ {x : T.domain | ∃ w, x = T.word w Ω} := by
  unfold schwartzWordSpan
  congr 1
  ext x
  constructor
  · rintro ⟨v,hv,w,rfl⟩
    exact ⟨w,congrArg (T.word w) (Subtype.ext (hv.trans hΩ.symm))⟩
  · rintro ⟨w,rfl⟩
    exact ⟨Ω,hΩ,w,rfl⟩

theorem schwartz_field_mem (l : Field) (f : 𝓢(Space,ℂ)) (x : T.domain)
    (hx : x ∈ T.schwartzWordSpan) : T.field l f x ∈ T.schwartzWordSpan := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨Ω,hΩ,w,rfl⟩ := h
    exact Submodule.subset_span ⟨Ω,hΩ,(l,f)::w,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

def wordDomain : Submodule ℂ T.H := T.schwartzWordSpan.map T.domain.subtype

theorem wordDomain_le : T.wordDomain ≤ T.domain := Submodule.map_subtype_le T.domain _

def wordInclusion : T.wordDomain →ₗ[ℂ] T.domain := Submodule.inclusion T.wordDomain_le

theorem wordInclusion_mem (v : T.wordDomain) : T.wordInclusion v ∈ T.schwartzWordSpan := by
  obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp v.property
  have h : x = T.wordInclusion v := Subtype.ext he
  exact h ▸ hx

def restrictToWords : QuantumTheory where
  H := T.H
  vacuum := T.vacuum
  domain := T.wordDomain
  field l f := (T.domain.subtype.comp ((T.field l f).comp T.wordInclusion)).codRestrict
    T.wordDomain (fun v => ⟨_,T.schwartz_field_mem l f _ (T.wordInclusion_mem v),rfl⟩)
  poincare := T.poincare
  continued := T.continued

theorem restrict_field (l : Field) (f : 𝓢(Space,ℂ)) (x : T.restrictToWords.domain) :
    T.wordInclusion (T.restrictToWords.field l f x) = T.field l f (T.wordInclusion x) := rfl

theorem restrict_word (w : List (Field × 𝓢(Space,ℂ))) (x : T.restrictToWords.domain) :
    T.wordInclusion (T.restrictToWords.word w x) = T.word w (T.wordInclusion x) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change T.wordInclusion (T.restrictToWords.field p.1 p.2 (T.restrictToWords.word w x)) =
      T.field p.1 p.2 (T.word w (T.wordInclusion x))
    rw [T.restrict_field,ih]

theorem restrict_word_val (w : List (Field × 𝓢(Space,ℂ))) (x : T.restrictToWords.domain) :
    (T.restrictToWords.word w x:T.restrictToWords.H) = (T.word w (T.wordInclusion x):T.H) :=
  congrArg (T.domain.subtype) (T.restrict_word w x)

theorem restrict_continued {k : ℕ} (l : Fin k → Field) :
    T.restrictToWords.continued l = T.continued l := rfl

theorem restrict_schwinger {k : ℕ} (l : Fin k → Field) (f : (Fin k → Space) → ℂ) :
    T.restrictToWords.schwinger l f = T.schwinger l f := rfl

theorem restrict_twoPoint (Ω : T.restrictToWords.domain) (f g : 𝓢(Space,ℂ)) :
    T.restrictToWords.twoPoint Ω f g = T.twoPoint (T.wordInclusion Ω) f g := rfl

theorem wordDomain_eq (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) :
    T.wordDomain = Submodule.span ℂ {x : T.H | ∃ w, x = T.word w Ω} := by
  rw [wordDomain,T.schwartzWordSpan_eq Ω hΩ,Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨z,⟨w,rfl⟩,rfl⟩
    exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩

theorem restrict_vacuum_mem (h : T.vacuum ∈ T.domain) :
    T.restrictToWords.vacuum ∈ T.restrictToWords.domain := by
  let Ω := (⟨T.vacuum,h⟩:T.domain)
  exact ⟨Ω,Submodule.subset_span ⟨Ω,rfl,[],rfl⟩,rfl⟩

end
end Paper.QuantumTheory
