import GapFromTarget.Dictionary.Data
noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}
  (S : Sector o d δ δstar F)

omit [AddCommGroup V] [Module ℂ V] in
private theorem field_words (v : V) (f : TargetReconstruction.Test)
    {χ : F.domain} (h : χ ∈ F.words Set.univ) :
    F.field v f χ ∈ F.words Set.univ := by
  change χ ∈ (F.words Set.univ).comap (F.field v f)
  refine (Submodule.span_le.mpr ?_ : F.words Set.univ ≤ _) h
  rintro _ ⟨w,Ω,e,_,rfl⟩
  exact Submodule.subset_span ⟨(v,f) :: w,Ω,e,fun _ _ => trivial,rfl⟩

include S

private theorem dense_words :
    Dense ((F.words Set.univ).map F.domain.subtype : Set F.H) := by
  apply S.wightman.cyclic.mono
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact ⟨_, Submodule.subset_span ⟨w,⟨F.vacuum,S.wightman.vacuum_mem⟩,rfl,fun _ _ => trivial,rfl⟩,rfl⟩

private def barTest (f : TargetReconstruction.Test) : TargetReconstruction.Test :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

private theorem move_field (v : V) (f : TargetReconstruction.Test) (ψ χ : F.domain) :
    ⟪(ψ : F.H), F.field v f χ⟫_ℂ = ⟪(F.field (o.star v) (barTest f) ψ : F.H), χ⟫_ℂ := by
  rw [← inner_conj_symm, S.wightman.adjoint v f (barTest f) χ ψ (fun _ => rfl), inner_conj_symm]

theorem star_limit (α : Fin 2) (J : V) (g : ℕ → TargetReconstruction.Test)
    (real : ∀ R x, g R x = conj (g R x))
    (lim : ∀ ψ ∈ F.words Set.univ, ∀ χ ∈ F.words Set.univ,
      Tendsto (fun R => ⟪(ψ : F.H), F.field J (g R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : F.H), S.Q α χ⟫_ℂ)) :
    ∀ ψ ∈ F.words Set.univ, ∀ χ ∈ F.words Set.univ,
      Tendsto (fun R => ⟪(ψ : F.H), F.field (o.star J) (g R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : F.H), S.Qstar α χ⟫_ℂ) := by
  intro ψ hp χ hc
  have k := (Complex.continuous_conj.tendsto _).comp (lim χ hc ψ hp)
  rw [← S.charges.adjoint, inner_conj_symm] at k
  exact k.congr' (Eventually.of_forall fun R => by
    simp only [Function.comp_apply, inner_conj_symm]
    exact S.wightman.adjoint J (g R) (g R) ψ χ (real R))

/-- On the right vector use the adjoints of the fixed local fields.
No convergence of charge integrals on arbitrary domain vectors is needed. -/
theorem one_limit (J v w : V) (Q : Module.End ℂ F.domain)
    (g : ℕ → TargetReconstruction.Test) (f : TargetReconstruction.Test)
    (lim : ∀ ψ ∈ F.words Set.univ, ∀ χ ∈ F.words Set.univ,
      Tendsto (fun R => ⟪(ψ : F.H), F.field J (g R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : F.H), Q χ⟫_ℂ))
    (var : ∀ χ, Q (F.field v f χ) - F.field (o.par v) f (Q χ) = F.field w f χ)
    (fixed : ∀ R χ, F.field J (g R) (F.field v f χ) - F.field (o.par v) f (F.field J (g R) χ) =
      F.field J (g 0) (F.field v f χ) - F.field (o.par v) f (F.field J (g 0) χ)) :
    ∀ χ, F.field J (g 0) (F.field v f χ) - F.field (o.par v) f (F.field J (g 0) χ) =
      F.field w f χ := by
  intro χ
  apply Subtype.ext
  apply S.dense_words.eq_of_inner_right ℂ
  rintro _ ⟨ψ,hp,rfl⟩
  change ⟪(ψ : F.H), (_ : F.domain)⟫_ℂ = ⟪(ψ : F.H), (_ : F.domain)⟫_ℂ
  let A := F.field (o.star v) (barTest f) (F.field (o.star J) (barTest (g 0)) ψ) -
    F.field (o.star J) (barTest (g 0)) (F.field (o.star (o.par v)) (barTest f) ψ)
  let B := F.field (o.star w) (barTest f) ψ
  have left (u : F.domain) :
      ⟪(ψ : F.H), (F.field J (g 0) (F.field v f u) - F.field (o.par v) f (F.field J (g 0) u) : F.domain)⟫_ℂ =
      ⟪(A : F.H), u⟫_ℂ := by
    simp only [A, Submodule.coe_sub, inner_sub_left, inner_sub_right, S.move_field]
  have right (u : F.domain) : ⟪(ψ : F.H), F.field w f u⟫_ℂ = ⟪(B : F.H), u⟫_ℂ := S.move_field _ _ _ _
  rw [left,right]
  suffices (A : F.H) = (B : F.H) by rw [this]
  apply S.dense_words.eq_of_inner_left ℂ
  rintro _ ⟨u,hu,rfl⟩
  change ⟪(A : F.H), u⟫_ℂ = ⟪(B : F.H), u⟫_ℂ
  rw [← left,← right,← var u]
  conv_rhs => rw [Submodule.coe_sub, inner_sub_right, S.move_field (o.par v)]
  have t := (lim ψ hp _ (field_words v f hu)).sub
    (lim _ (field_words (o.star (o.par v)) (barTest f) hp) u hu)
  refine tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ))) (t.congr' ?_)
  filter_upwards with R
  rw [← fixed R u, Submodule.coe_sub, inner_sub_right, S.move_field (o.par v)]

end GapFromTarget.Dictionary.Sector
