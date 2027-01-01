import TargetReconstruction.WardInputs.Nodes
import TargetReconstruction.Identities.Density
import TargetReconstruction.Identities.Separable

namespace TargetReconstruction.Ward
open MeasureTheory Filter SectorIdentity
open scoped InnerProductSpace ComplexConjugate
noncomputable section

namespace Vanish

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V}

omit [AddCommGroup V] [Module ℂ V] in
/-- A prefix acts additively on the two terms of the variation. -/
theorem word_add (u : Word V) (x y : T.domain) :
    T.word u (x + y) = T.word u x + T.word u y := by
  induction u with
  | nil => rfl
  | cons e u ih => exact (congrArg (T.field e.1 e.2) ih).trans (map_add _ _ _)

omit [AddCommGroup V] [Module ℂ V] in
/-- Every word sends zero to zero. -/
theorem word_zero (u : Word V) : T.word u 0 = 0 := by
  induction u with
  | nil => rfl
  | cons e u ih => exact (congrArg (T.field e.1 e.2) ih).trans (map_zero _)

/-- Splitting off the first variation extends the prefix in the remaining term. -/
theorem split (D : V →ₗ[ℂ] V) (e : V × Test) (u w : Word V) (χ Ω : T.domain) :
    ⟪χ, T.word u (T.vary o D (e :: w) Ω)⟫_ℂ =
      ⟪χ, T.word (u ++ (D e.1, e.2) :: w) Ω⟫_ℂ +
      ⟪χ, T.word (u ++ [(o.par e.1, e.2)]) (T.vary o D w Ω)⟫_ℂ := by
  rw [Theory.vary, word_add, inner_add_right, append_word, append_word]
  rfl

/-- The partial average formula for words extends to a varied suffix after any prefix. -/
theorem mean_vary (h : Wightman o T) (hw : ∀ s, Wightman o (F s)) (χ : T.domain)
    (hp : ∀ w : Word V, Mean P (fun s => ⟪vac (hw s), (F s).word w (vac (hw s))⟫_ℂ)
      ⟪χ, T.word w (vac h)⟫_ℂ)
    (D : V →ₗ[ℂ] V) (u w : Word V) :
    Mean P (fun s => ⟪vac (hw s), (F s).word u ((F s).vary o D w (vac (hw s)))⟫_ℂ)
      ⟪χ, T.word u (T.vary o D w (vac h))⟫_ℂ := by
  induction w generalizing u with
  | nil =>
    simp only [Theory.vary, word_zero, inner_zero_right]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | cons e w ih =>
    simp only [split]
    obtain ⟨hi, he⟩ := hp (u ++ (D e.1, e.2) :: w)
    obtain ⟨hj, hf⟩ := ih (u ++ [(o.par e.1, e.2)])
    exact ⟨hi.add hj, (integral_add hi hj).trans (congrArg₂ (· + ·) he hf)⟩

/-- Orthogonality to invariant vectors forces each fixed varied expectation to vanish almost everywhere. -/
theorem fixed_word {h : Wightman o T} (dec : Decomposes o T h P F) (D : V →ₗ[ℂ] V)
    (w : Word V) (hz : ∀ χ : T.H, (∀ a, T.poincare a 1 χ = χ) →
      ⟪χ, T.vary o D w (vac h)⟫_ℂ = 0) :
    ∀ᵐ s ∂P, ⟪vac (dec.wightman s), (F s).vary o D w (vac (dec.wightman s))⟫_ℂ = 0 := by
  let g (s : S) := ⟪vac (dec.wightman s), (F s).vary o D w (vac (dec.wightman s))⟫_ℂ
  have ha (A : Set S) (hA : MeasurableSet A) : Mean (P.restrict A) g 0 := by
    obtain ⟨χ, hχ, -, hp⟩ := dec.part A hA
    rw [← hz χ hχ]
    exact mean_vary h dec.wightman χ (P := P.restrict A)
      (fun u => ⟨(hp u).1.restrict, (hp u).2⟩) D [] w
  have hi : Integrable g P := by
    simpa only [Measure.restrict_univ] using (ha Set.univ MeasurableSet.univ).1
  exact hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => (ha A hA).2

variable {b : ℕ → V} {E : Set Test}

/-- A continuous dependence on tests and linear dependence on labels extend a scalar identity. -/
theorem extend_letter (hb : Submodule.span ℂ (Set.range b) = ⊤) (hd : Dense E)
    (L : V → Test → ℂ) (hc : ∀ v, Continuous (L v))
    (hl : ∀ (z : ℂ) v v' f, L (z • v + v') f = z * L v f + L v' f)
    (hz : ∀ i (g : E), L (b i) g = 0) (v : V) (f : Test) : L v f = 0 := by
  have h0 : L 0 f = 0 := by simpa using hl (-1) 0 0 f
  have hv : v ∈ Submodule.span ℂ (Set.range b) := by rw [hb]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact congrFun (Continuous.ext_on hd (hc _) (continuous_const (y := (0 : ℂ)))
      (fun g hg => hz i ⟨g,hg⟩)) f
  | zero => exact h0
  | add v w _ _ ih jh => simpa [ih, jh] using hl 1 v w f
  | smul z v _ ih => simpa [ih, h0] using hl z v 0 f

/-- Moving fields to the left produces a sum involving the word and its variation. -/
def pair (h : Wightman o T) (D : V →ₗ[ℂ] V) (χ ψ : T.domain) (w : Word V) : ℂ :=
  ⟪χ, T.word w (vac h)⟫_ℂ + ⟪ψ, T.vary o D w (vac h)⟫_ℂ

/-- The first letter acts on the ordinary suffix twice and on the varied suffix once. -/
theorem pair_cons (h : Wightman o T) (D : V →ₗ[ℂ] V) (χ ψ : T.domain)
    (v : V) (f : Test) (w : Word V) :
    pair h D χ ψ ((v,f) :: w) =
      ⟪χ, T.field v f (T.word w (vac h))⟫_ℂ +
      (⟪ψ, T.field (D v) f (T.word w (vac h))⟫_ℂ +
        ⟪ψ, T.field (o.par v) f (T.vary o D w (vac h))⟫_ℂ) := by
  rw [pair, Theory.vary, inner_add_right]
  rfl

/-- The adjoint identity absorbs the first letter into the two vectors on the left. -/
theorem move (h : Wightman o T) (D : V →ₗ[ℂ] V) (χ ψ : T.domain)
    (v : V) (f : Test) (w : Word V) :
    pair h D χ ψ ((v,f) :: w) =
      pair h D (T.field (o.star v) (conjugateTest f) χ +
        T.field (o.star (D v)) (conjugateTest f) ψ)
        (T.field (o.star (o.par v)) (conjugateTest f) ψ) w := by
  have adj (x : V) (ξ η : T.domain) :
      ⟪T.field (o.star x) (conjugateTest f) ξ, η⟫_ℂ = ⟪ξ, T.field x f η⟫_ℂ := by
    change ⟪(T.field (o.star x) (conjugateTest f) ξ : T.H), η⟫_ℂ = ⟪(ξ : T.H), T.field x f η⟫_ℂ
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ)
      (h.adjoint x f (conjugateTest f) η ξ (fun _ => rfl)).symm
  rw [pair_cons, pair, inner_add_left, adj, adj, adj, add_assoc]

/-- Vanishing of the paired expression on the countable family extends to every word. -/
theorem extend_words (h : Wightman o T) (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (hd : Dense E) (D : V →ₗ[ℂ] V) (χ ψ : T.domain)
    (hz : ∀ a : List (ℕ × E), pair h D χ ψ (decode b a) = 0) (w : Word V) :
    pair h D χ ψ w = 0 := by
  induction w generalizing χ ψ with
  | nil => exact hz []
  | cons e w ih =>
    refine extend_letter hb hd (fun v f => pair h D χ ψ ((v,f) :: w)) ?_ ?_ ?_ e.1 e.2
    · intro v
      simp only [pair_cons]
      exact (h.tempered _ _ _).add ((h.tempered _ _ _).add (h.tempered _ _ _))
    · intro z v v' f
      simp only [pair_cons, map_add, map_smul, h.linear_label, inner_add_right, inner_smul_right]
      ring
    · intro i g
      rw [move]
      apply ih
      intro a
      rw [← move]
      exact hz ((i,g) :: a)

end Vanish

/-- Outside a single null set the vacuum expectation of every varied word vanishes. -/
theorem vanishNode : VanishNode := by
  intro V _ _ o T hT hb S _ P F dec D hz
  obtain ⟨b, hb⟩ := hb
  letI := test_separable
  obtain ⟨E, ce, hd⟩ := TopologicalSpace.exists_countable_dense Test
  haveI : Countable E := ce.to_subtype
  have ha := ae_all_iff.mpr fun a : List (ℕ × E) =>
    Vanish.fixed_word dec D (decode b a) (hz _ (vac hT) rfl)
  filter_upwards [ha] with s hs
  intro w Ω hΩ
  have he : Ω = vac (dec.wightman s) := Subtype.ext hΩ
  subst Ω
  have h := dec.wightman s
  have hp (a : List (ℕ × E)) : Vanish.pair h D 0 (vac h) (decode b a) = 0 := by
    rw [Vanish.pair, inner_zero_left, zero_add]
    exact hs a
  have hw := Vanish.extend_words h hb hd D 0 (vac h) hp w
  rw [Vanish.pair, inner_zero_left, zero_add] at hw
  exact hw

end
end TargetReconstruction.Ward
