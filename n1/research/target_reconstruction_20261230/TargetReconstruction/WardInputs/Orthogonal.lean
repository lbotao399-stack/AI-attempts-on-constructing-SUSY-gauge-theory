import TargetReconstruction.WardInputs.Nodes
import TargetReconstruction.Root.AlgebraBracket
import TargetReconstruction.WickClause.Words
import TargetReconstruction.Identities.Words

namespace TargetReconstruction.Ward
open Matrix Complex Paper
open scoped InnerProductSpace ComplexConjugate
noncomputable section

namespace Orthogonal

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {D : V →ₗ[ℂ] V} {δ : Fin 2 → V →ₗ[ℂ] V} {Ω : T.domain}

/-- The Ward identity moves the variation off the right word onto a vector depending only on the left word. -/
theorem move_variation (h : Wightman o T) (hv : Vanishes o T D)
    (hΩ : (Ω : T.H) = T.vacuum) (u : Word V) :
    ∃ y : T.domain, ∀ w : Word V,
      ⟪(T.word u Ω : T.H), T.vary o D w Ω⟫_ℂ = ⟪(y : T.H), T.word w Ω⟫_ℂ := by
  induction u with
  | nil =>
    refine ⟨0, fun w => ?_⟩
    change ⟪(Ω : T.H), T.vary o D w Ω⟫_ℂ = ⟪(0 : T.H), T.word w Ω⟫_ℂ
    rw [hΩ, hv w Ω hΩ, inner_zero_left]
  | cons e u ih =>
    obtain ⟨v,f⟩ := e
    obtain ⟨y,hy⟩ := ih
    let g := SectorIdentity.conjugateTest f
    have hg : ∀ x, g x = conj (f x) := fun _ => rfl
    have hf : ∀ x, f x = conj (g x) := fun x => by rw [hg, starRingEnd_self_apply]
    let b := o.par (o.star v)
    refine ⟨T.field (o.star b) f y - T.field (o.star (D b)) f (T.word u Ω), fun w => ?_⟩
    have hw := hy ((b,g) :: w)
    change ⟪(T.word u Ω : T.H), T.vary o D ((b,g) :: w) Ω⟫_ℂ =
      ⟪(y : T.H), T.field b g (T.word w Ω)⟫_ℂ at hw
    have hb : o.par b = o.star v := Algebra.par_twice o _
    rw [Theory.vary, hb, Submodule.coe_add, inner_add_right] at hw
    change ⟪(T.field v f (T.word u Ω) : T.H), T.vary o D w Ω⟫_ℂ = _
    rw [Submodule.coe_sub, inner_sub_left, h.adjoint v f g _ _ hg,
      Algebra.adj h b g f hf, Algebra.adj h (D b) g f hf]
    exact eq_sub_of_add_eq' hw

/-- A pure translation acts on the test function of a field. -/
theorem translate_field (h : Wightman o T) (a : Space) (v : V) (f : Test)
    {ψ χ : T.domain} (he : T.poincare a 1 ψ = χ) :
    T.poincare a 1 (T.field v f ψ) = T.field v (f.compSubConstCLM ℂ a) χ := by
  have hc : IsConj 1 1 := by
    unfold IsConj
    ext i j
    simp [Matrix.one_apply, apply_ite]
  have hr : o.rot (1,1) = 1 := map_one o.rot
  rw [h.covariant a 1 1 v f (f.compSubConstCLM ℂ a) ψ χ hc _ he, hr]
  · rfl
  · intro x
    simp [Wick.lorentz_one, SchwartzMap.compSubConstCLM_apply]

/-- Translating a word and its variation uses the same translated tests. -/
theorem translate (h : Wightman o T) (D : V →ₗ[ℂ] V) (hΩ : (Ω : T.H) = T.vacuum)
    (a : Space) (w : Word V) :
    ∃ t : Word V, T.poincare a 1 (T.word w Ω) = T.word t Ω ∧
      T.poincare a 1 (T.vary o D w Ω) = T.vary o D t Ω := by
  induction w with
  | nil =>
    refine ⟨[], ?_, by simp [Theory.vary]⟩
    change T.poincare a 1 Ω = Ω
    rw [hΩ, h.vacuum_invariant]
  | cons e w ih =>
    obtain ⟨t,ht,hd⟩ := ih
    refine ⟨(e.1,e.2.compSubConstCLM ℂ a) :: t, translate_field h a _ _ ht, ?_⟩
    rw [Theory.vary, Theory.vary, Submodule.coe_add, Submodule.coe_add, map_add,
      translate_field h a _ _ ht, translate_field h a _ _ hd]

/-- The central rotation changes the sign of the spinor variation of a field. -/
theorem odd_field (hr : Rotates o T δ) (α : Fin 2) (v : V) (f : Test) :
    T.field (o.par (δ α v)) f = -T.field (δ α (o.par v)) f := by
  have hi : (-1 : SL2)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  refine (hr _ _ isConj_neg_one α v f).trans ?_
  have hn := neg_one_smul ℂ (T.field (δ α (o.par v)) f)
  fin_cases α <;> simp [hi, Ops.par] <;> exact hn

/-- The central rotation acts by parity on each label. -/
theorem turn_field (h : Wightman o T) (v : V) (f : Test)
    {ψ χ : T.domain} (he : T.poincare 0 (-1) ψ = χ) :
    T.poincare 0 (-1) (T.field v f ψ) = T.field (o.par v) f χ :=
  h.covariant 0 (-1) (-1) v f f ψ χ isConj_neg_one (fun _ => by simp [lorentz_neg_one]) he

/-- The rotated variation is the negative of the variation of the rotated word. -/
theorem turn (h : Wightman o T) (hr : Rotates o T δ) (α : Fin 2)
    (hΩ : (Ω : T.H) = T.vacuum) (w : Word V) :
    ∃ t : Word V, T.poincare 0 (-1) (T.word w Ω) = T.word t Ω ∧
      T.poincare 0 (-1) (T.vary o (δ α) w Ω) = ↑(-T.vary o (δ α) t Ω) := by
  induction w with
  | nil =>
    refine ⟨[], ?_, by simp [Theory.vary]⟩
    change T.poincare 0 (-1) Ω = Ω
    rw [hΩ, h.vacuum_invariant]
  | cons e w ih =>
    obtain ⟨t,ht,hd⟩ := ih
    refine ⟨(o.par e.1,e.2) :: t, turn_field h _ _ ht, ?_⟩
    rw [Theory.vary, Theory.vary, Submodule.coe_add, map_add, turn_field h _ _ ht,
      turn_field h _ _ hd, odd_field hr, LinearMap.neg_apply, map_neg, neg_add, Submodule.coe_add]

/-- The mean preserves identities between matrix elements of translations. -/
def Passes (T : Theory V) (P : T.H →L[ℂ] T.H) : Prop :=
  ∀ x y x' y', (∀ a, ⟪x, T.poincare a 1 y⟫_ℂ = ⟪x', T.poincare a 1 y'⟫_ℂ) →
    ⟪x, P y⟫_ℂ = ⟪x', P y'⟫_ℂ

variable {P : T.H →L[ℂ] T.H}

/-- The same left vector represents the varied matrix element after averaging translations. -/
theorem averaged (h : Wightman o T) (hp : Passes T P) (hv : Vanishes o T D)
    (hΩ : (Ω : T.H) = T.vacuum) (u : Word V) :
    ∃ y : T.H, ∀ w : Word V,
      ⟪(T.word u Ω : T.H), P (T.vary o D w Ω)⟫_ℂ = ⟪y, P (T.word w Ω)⟫_ℂ := by
  obtain ⟨y,hy⟩ := move_variation h hv hΩ u
  refine ⟨y, fun w => hp _ _ _ _ fun a => ?_⟩
  obtain ⟨t,ht,hd⟩ := translate h D hΩ a w
  rw [hd, ht]
  exact hy t

/-- Cyclicity lets us compare projected variations by testing against every word vector. -/
theorem projected_eq (h : Wightman o T) (hp : Passes T P) (hv : Vanishes o T D)
    (hΩ : (Ω : T.H) = T.vacuum) {w t : Word V} (he : P (T.word w Ω) = P (T.word t Ω)) :
    P (T.vary o D w Ω) = P (T.vary o D t Ω) := by
  suffices innerSLFlip ℂ (P (T.vary o D w Ω)) = innerSLFlip ℂ (P (T.vary o D t Ω)) from
    ext_inner_left ℂ fun x => DFunLike.congr_fun this x
  apply ContinuousLinearMap.ext_on h.cyclic
  rintro _ ⟨u,rfl⟩
  have hω : (⟨T.vacuum,h.vacuum_mem⟩ : T.domain) = Ω := Subtype.ext hΩ.symm
  obtain ⟨y,hy⟩ := averaged h hp hv hΩ u
  rw [hω, innerSLFlip_apply_apply, innerSLFlip_apply_apply, hy, hy, he]

omit [AddCommGroup V] [Module ℂ V] in
/-- The central rotation fixes the range of the symmetric mean and thus disappears before projection. -/
theorem project_turn (hs : ∀ v w, ⟪P v, w⟫_ℂ = ⟪v, P w⟫_ℂ)
    (hj : ∀ v, T.poincare 0 (-1) (P v) = P v) (x : T.H) :
    P (T.poincare 0 (-1) x) = P x := by
  apply ext_inner_left ℂ
  intro v
  rw [← hs, ← hs, ← (T.poincare 0 (-1)).inner_map_map (P v) x, hj]

/-- The projection of a varied word equals its own negative and hence vanishes. -/
theorem projected_zero (h : Wightman o T) (hp : Passes T P)
    (hj : ∀ x, P (T.poincare 0 (-1) x) = P x) (hr : Rotates o T δ)
    (α : Fin 2) (hv : Vanishes o T (δ α)) (hΩ : (Ω : T.H) = T.vacuum) (w : Word V) :
    P (T.vary o (δ α) w Ω) = 0 := by
  obtain ⟨t,ht,hd⟩ := turn h hr α hΩ w
  have he : P (T.word w Ω) = P (T.word t Ω) := by rw [← ht, hj]
  have e := hj (T.vary o (δ α) w Ω)
  rw [hd, Submodule.coe_neg, map_neg, ← projected_eq h hp hv hΩ he] at e
  apply ext_inner_left ℂ
  intro x
  rw [inner_zero_right, ← CharZero.neg_eq_self_iff, ← inner_neg_right, e]

end Orthogonal

open Orthogonal

/-- The Ward identity and spinor covariance make varied words orthogonal to all translation invariant vectors. -/
theorem orthogonalNode : OrthogonalNode := by
  intro mean V _ _ o T h hi δ hv hr α w Ω hΩ Ω' hΩ'
  have mul (a b : Space) :
      T.poincare (a + b) 1 = (T.poincare b 1).trans (T.poincare a 1) := by
    simpa only [Wick.lorentz_one, Matrix.one_mulVec, WithLp.toLp_ofLp, one_mul]
      using h.poincare_mul a b 1 1
  have cont (ψ : T.H) : Continuous fun a => T.poincare a 1 ψ :=
    (h.poincare_continuous ψ).comp (continuous_id.prodMk continuous_const)
  obtain ⟨P,hinv,hfix,hs,hp⟩ := mean T.H (fun a => T.poincare a 1) h.poincare_one mul cont
  have hj := project_turn (T := T) (P := P) hs (fun v => hi (P v) (hinv v) (-1))
  have hz := projected_zero h hp hj hr α (hv α) hΩ w
  rw [← hfix Ω' hΩ', hs, hz, inner_zero_right]

end
end TargetReconstruction.Ward
