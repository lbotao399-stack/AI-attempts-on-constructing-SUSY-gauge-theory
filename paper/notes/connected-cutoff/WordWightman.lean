import WordRestriction
import LorentzSmear

/-! The Wightman axioms on the algebraic span of Schwartz words.
The Hilbert representation, vacuum and analytic continuation are unchanged. -/
namespace Paper.IsWightman
open Matrix
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory} (hw : IsWightman T)
include hw

theorem word_poincare (a : Space) (A : SpecialLinearGroup (Fin 2) ℂ)
    (v : T.H) (hv : v ∈ T.wordDomain) : T.poincare a A v ∈ T.wordDomain := by
  let Ω := (⟨T.vacuum,hw.vacuum_mem⟩:T.domain)
  rw [T.wordDomain_eq Ω rfl] at hv
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    induction w with
    | nil =>
      change T.poincare a A T.vacuum ∈ T.wordDomain
      rw [hw.vacuum_invariant]
      exact T.restrict_vacuum_mem hw.vacuum_mem
    | cons p w ih =>
      obtain ⟨l,f⟩ := p
      let x := T.word w Ω
      let χ := T.wordInclusion ⟨T.poincare a A x,ih⟩
      have hχ : χ ∈ T.schwartzWordSpan := T.wordInclusion_mem _
      change T.poincare a A (T.field l f x) ∈ T.wordDomain
      rw [hw.covariant a A l f (poincareSmear a A f) x χ (poincareSmear_apply a A f) rfl]
      refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
      exact ⟨_,T.schwartz_field_mem m (poincareSmear a A f) χ hχ,rfl⟩

theorem restricted_word_span (Ω : T.restrictToWords.domain)
    (hΩ : (Ω:T.restrictToWords.H) = T.restrictToWords.vacuum) :
    ∀ x : T.restrictToWords.domain, x ∈ Submodule.span ℂ
      {v : T.restrictToWords.domain | ∃ w, v = T.restrictToWords.word w Ω} := by
  let Ω' := (⟨T.vacuum,hw.vacuum_mem⟩:T.domain)
  have he : T.wordInclusion Ω = Ω' := Subtype.ext hΩ
  let M := Submodule.span ℂ {v : T.restrictToWords.domain | ∃ w, v = T.restrictToWords.word w Ω}
  have hM : T.schwartzWordSpan ≤ M.map T.wordInclusion := by
    rw [T.schwartzWordSpan_eq Ω' rfl]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    have hwM : T.restrictToWords.word w Ω ∈ M := Submodule.subset_span ⟨w,rfl⟩
    refine ⟨T.restrictToWords.word w Ω,hwM,?_⟩
    rw [T.restrict_word,he]
  intro x
  obtain ⟨y,hy,hxy⟩ := hM (T.wordInclusion_mem x)
  have eq : y = x := Submodule.inclusion_injective T.wordDomain_le hxy
  exact eq ▸ hy

theorem word_restriction : IsWightman T.restrictToWords := by
  let Ω := (⟨T.vacuum,hw.vacuum_mem⟩:T.domain)
  let Ω' : T.restrictToWords.domain := ⟨_,T.restrict_vacuum_mem hw.vacuum_mem⟩
  have hwords (w : List (Field × 𝓢(Space,ℂ))) :
      (T.restrictToWords.word w Ω':T.restrictToWords.H) = (T.word w Ω:T.H) :=
    T.restrict_word_val w Ω'
  exact {
    vacuum_unit := hw.vacuum_unit
    vacuum_mem := Ω'.property
    cyclic := by
      change Dense (Submodule.span ℂ {x : T.restrictToWords.H |
        ∃ w, x = T.restrictToWords.word w Ω'} : Set T.restrictToWords.H)
      simp_rw [hwords]
      exact hw.cyclic
    linear := fun l z f g x => Subtype.ext (congrArg T.domain.subtype
      (hw.linear l z f g (T.wordInclusion x)))
    tempered := fun l x y => hw.tempered l (T.wordInclusion x) (T.wordInclusion y)
    adjoint := fun l f g x y hg => hw.adjoint l f g (T.wordInclusion x) (T.wordInclusion y) hg
    poincare_one := hw.poincare_one
    poincare_mul := hw.poincare_mul
    poincare_continuous := hw.poincare_continuous
    poincare_domain := hw.word_poincare
    momentum_domain := fun μ x hx => hw.momentum_domain μ x (T.wordDomain_le hx)
    spectrum := hw.spectrum
    vacuum_invariant := hw.vacuum_invariant
    vacuum_unique := hw.vacuum_unique
    covariant := fun a A l f g x y hg hx =>
      hw.covariant a A l f g (T.wordInclusion x) (T.wordInclusion y) hg hx
    local_ := fun l m f g hs x => Subtype.ext (congrArg T.domain.subtype
      (hw.local_ l m f g hs (T.wordInclusion x)))
    antisymmetric := fun ρ σ α f x => Subtype.ext (congrArg T.domain.subtype
      (hw.antisymmetric ρ σ α f (T.wordInclusion x)))
    analytic := fun l => hw.analytic l
    boundary := by
      intro k l f
      refine ⟨(hw.boundary l f).1,?_⟩
      rw [hwords]
      exact (hw.boundary l f).2
  }

end
end Paper.IsWightman
