import ChargeLimit.Accretive

/-! The converse using the surjective Gelfand transform.
Factor the Hermitian part as a square without an order on ℂ. -/
noncomputable section
open WeakDual Complex
open scoped InnerProductSpace
namespace ChargeLimit.Spectral.Rep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Rep H)

theorem accretive_iff (b : R.algebra) :
    (∀ v, 0 ≤ (⟪v,b.val v⟫_ℂ).re) ↔ ∀ φ : R.Character, 0 ≤ (φ b).re := by
  refine ⟨fun h φ => R.accretive φ b h,?_⟩
  intro h v
  let G := gelfandTransform ℂ R.algebra
  let g : C(R.Character,ℂ) := ⟨fun φ => (Real.sqrt (φ b).re : ℂ),
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (G b).continuous).sqrt⟩
  obtain ⟨a,ha⟩ := (gelfandTransform_bijective R.algebra).surjective g
  have he (φ : R.Character) : φ a = (Real.sqrt (φ b).re : ℂ) :=
    DFunLike.congr_fun ha φ
  have hs : b + star b = star a * a + star a * a := by
    apply sub_eq_zero.mp
    refine R.characters_separate fun φ => ?_
    rw [map_sub,map_add,map_add,map_star,map_mul,map_star,he,Complex.star_def,
      Complex.conj_ofReal,← ofReal_mul,← pow_two,Real.sq_sqrt (h φ)]
    exact sub_eq_zero.mpr (by simpa [two_mul] using Complex.add_conj (φ b))
  have hv := congrArg (fun t : R.algebra => ⟪v,t.val v⟫_ℂ) hs
  change ⟪v,b.val v + star b.val v⟫_ℂ =
    ⟪v,star a.val (a.val v) + star a.val (a.val v)⟫_ℂ at hv
  rw [inner_add_right,inner_add_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (b.val v) v] at hv
  have hr := congrArg Complex.re hv
  simp only [add_re,conj_re] at hr
  have hn : 0 ≤ (⟪a.val v,a.val v⟫_ℂ).re :=
    (sq_nonneg _).trans_eq (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
  linarith

end ChargeLimit.Spectral.Rep
