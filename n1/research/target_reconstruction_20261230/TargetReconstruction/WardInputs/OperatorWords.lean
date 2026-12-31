import TargetReconstruction.WardInputs.Nodes
import TargetReconstruction.Root.AlgebraBracket

namespace TargetReconstruction.Ward.Operator
open Matrix Paper
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

/-- The Poincaré action restricts to the common domain. -/
def move (W : Wightman o T) (a : Space) (A : SL2) : Module.End ℂ T.domain :=
  (T.poincare a A).toLinearEquiv.toLinearMap.restrict (W.poincare_domain a A)

/-- Moving a field changes its label and test function. -/
theorem move_field (W : Wightman o T) (a : Space) {A B : SL2} (hB : IsConj A B)
    (v : V) {f g : Test} (hg : ∀ x : Space, g (a + WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)) = f x)
    (ψ : T.domain) :
    move W a A (T.field v f ψ) = T.field (o.rot (A,B) v) g (move W a A ψ) :=
  Subtype.ext (W.covariant a A B v f g ψ (move W a A ψ) hB hg rfl)

/-- Conjugating the adjoint identity by parity moves a field across the inner product. -/
theorem par_adj (W : Wightman o T) (v : V) (f g : Test) (hg : ∀ x, g x = conj (f x))
    (ψ χ : T.domain) :
    ⟪T.field v f ψ, χ⟫_ℂ = ⟪ψ, T.field (o.par (o.star (o.par v))) g χ⟫_ℂ := by
  let U := move W 0 (-1)
  have turn (u : V) (t : Test) (x : T.domain) :
      U (T.field u t x) = T.field (o.par u) t (U x) :=
    move_field W 0 isConj_neg_one u (f := t) (g := t) (by simp [lorentz_neg_one]) x
  have iso (x y : T.domain) : ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (T.poincare 0 (-1)).inner_map_map (x : T.H) (y : T.H)
  rw [← iso (T.field v f ψ) χ, ← iso ψ (T.field _ g χ), turn, turn, Algebra.par_twice]
  exact W.adjoint _ _ _ _ _ hg

/-- The varied adjoint letter contributes the negative of the varied letter on the right. -/
theorem adjoint_letter (W : Wightman o T) (D : Module.End ℂ V) (v : V)
    (f g : Test) (hg : ∀ x, g x = conj (f x)) (ψ χ : T.domain) :
    ⟪T.field (o.adjointVariation D v) f ψ, χ⟫_ℂ =
      -⟪ψ, T.field (D (o.star (o.par v))) g χ⟫_ℂ := by
  let t := D (o.star (o.par v))
  have h : T.field (o.adjointVariation D v) f ψ = -T.field (o.star t) f ψ :=
    map_neg (W.labelMap f ψ) (o.star t)
  rw [h, inner_neg_left]
  exact congrArg Neg.neg (Algebra.adj W t g f (fun x => by rw [hg, starRingEnd_self_apply]) ψ χ)

/-- Moving the leading letter reduces the adjoint Ward identity to the shorter left word. -/
theorem adjoint_cons (W : Wightman o T) (D : Module.End ℂ V) (v : V) (f : Test)
    (ψ ψ' χ χ' : T.domain) (g : Test) (hg : ∀ x, g x = conj (f x))
    (h : ⟪ψ', T.field (o.star (o.par v)) g χ⟫_ℂ =
      ⟪ψ, T.field (D (o.star (o.par v))) g χ + T.field (o.par (o.star (o.par v))) g χ'⟫_ℂ) :
    ⟪T.field (o.adjointVariation D v) f ψ + T.field (o.par v) f ψ', χ⟫_ℂ =
      ⟪T.field v f ψ, χ'⟫_ℂ := by
  have ha : ⟪T.field (o.par v) f ψ', χ⟫_ℂ = ⟪ψ', T.field (o.star (o.par v)) g χ⟫_ℂ :=
    W.adjoint _ _ _ _ _ hg
  rw [inner_add_left, adjoint_letter W D v f g hg, ha, h, inner_add_right,
    neg_add_cancel_left, par_adj W v f g hg]

/-- A vector is determined by its inner products with the vacuum words. -/
theorem separate (W : Wightman o T) (Ω : T.domain) (hΩ : (Ω : T.H) = T.vacuum)
    (x y : T.domain) (h : ∀ w, ⟪T.word w Ω, x⟫_ℂ = ⟪T.word w Ω, y⟫_ℂ) : x = y := by
  apply Subtype.ext
  apply W.cyclic.eq_of_inner_right ℂ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w,rfl⟩ := hz
    have e : (⟨T.vacuum,W.vacuum_mem⟩ : T.domain) = Ω := Subtype.ext hΩ.symm
    rw [e]
    exact h w
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_left,inner_add_left,ha,hb]
  | smul _ _ _ ha => rw [inner_smul_left,inner_smul_left,ha]

/-- A variation with a formal adjoint on words extends linearly to the common domain. -/
theorem extend (W : Wightman o T) (D E : Module.End ℂ V)
    (Ω : T.domain) (hΩ : (Ω : T.H) = T.vacuum)
    (h : ∀ u w, ⟪T.vary o E u Ω, T.word w Ω⟫_ℂ = ⟪T.word u Ω, T.vary o D w Ω⟫_ℂ) :
    ∃ q : Module.End ℂ T.domain, ∀ w, q (T.word w Ω) = T.vary o D w Ω := by
  let F : T.domain →ₗ[ℂ] (Word V → ℂ) := LinearMap.pi fun u => innerₛₗ ℂ (T.word u Ω)
  let G : T.domain →ₗ[ℂ] (Word V → ℂ) := LinearMap.pi fun u => innerₛₗ ℂ (T.vary o E u Ω)
  have hinj : F.ker = ⊥ := LinearMap.ker_eq_bot.mpr fun x y e =>
    separate W Ω hΩ x y (fun w => congrFun e w)
  refine ⟨F.leftInverse.comp G, fun w => ?_⟩
  have he : G (T.word w Ω) = F (T.vary o D w Ω) := funext fun u => h u w
  rw [LinearMap.comp_apply, he, LinearMap.leftInverse_apply_of_inj hinj]

end
end TargetReconstruction.Ward.Operator
