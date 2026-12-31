import TargetReconstruction.Identities.Words

namespace TargetReconstruction.SectorIdentity
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {b : ℕ → V} {D : Set Test}

def decode (b : ℕ → V) {D : Set Test} (a : List (ℕ × D)) : Word V :=
  a.map fun e => (b e.1, e.2.val)

/-- A matrix element vanishing on generating labels and dense tests vanishes everywhere. -/
private theorem extend_field (h : Wightman o T) (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (hd : Dense D) (χ ψ : T.domain)
    (hz : ∀ i (g : D), ⟪χ, T.field (b i) g ψ⟫_ℂ = 0) (v : V) (f : Test) :
    ⟪χ, T.field v f ψ⟫_ℂ = 0 := by
  have hzero : T.field 0 f ψ = 0 := by
    simpa using h.linear_label (-1) (0 : V) 0 f ψ
  have hv : v ∈ Submodule.span ℂ (Set.range b) := by rw [hb]; trivial
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    have hc : Continuous fun g => ⟪χ, T.field (b i) g ψ⟫_ℂ := h.tempered _ _ _
    exact congrFun (Continuous.ext_on hd hc (continuous_const (y := (0 : ℂ)))
      (fun g hg => hz i ⟨g,hg⟩)) f
  | zero => rw [hzero, inner_zero_right]
  | add v w _ _ ih jh =>
    have ha := h.linear_label 1 v w f ψ
    simp only [one_smul] at ha
    rw [ha, inner_add_right, ih, jh, add_zero]
  | smul z v _ ih =>
    have hs := h.linear_label z v 0 f ψ
    rw [add_zero, hzero, add_zero] at hs
    rw [hs, inner_smul_right, ih, mul_zero]

/-- Moving the first letter across the inner product reduces extension to shorter words. -/
private theorem extend_words (h : Wightman o T) (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (hd : Dense D) (χ : T.domain)
    (hz : ∀ a : List (ℕ × D), ⟪χ, T.word (decode b a) (vac h)⟫_ℂ = 0) (w : Word V) :
    ⟪χ, T.word w (vac h)⟫_ℂ = 0 := by
  induction w generalizing χ with
  | nil => exact hz []
  | cons e w ih =>
    refine extend_field h hb hd χ (T.word w (vac h)) ?_ e.1 e.2
    intro i g
    let u : Word V := [(b i, g.val)]
    change ⟪χ, T.word u (T.word w (vac h))⟫_ℂ = 0
    rw [inner_eq_zero_symm, adjoint_word h, inner_eq_zero_symm]
    apply ih
    intro a
    rw [inner_eq_zero_symm, ← adjoint_word h, inner_eq_zero_symm]
    exact hz ((i,g) :: a)

/-- Cyclicity makes the countably generated family of word vectors total. -/
theorem total (h : Wightman o T) (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (hd : Dense D) (χ : T.domain)
    (hz : ∀ a : List (ℕ × D), ⟪χ, T.word (decode b a) (vac h)⟫_ℂ = 0) : χ = 0 := by
  have hc : Continuous fun y : T.H => ⟪(χ : T.H), y⟫_ℂ := continuous_const.inner continuous_id
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine congrFun (Continuous.ext_on h.cyclic hc (continuous_const (y := (0 : ℂ))) ?_) (χ : T.H)
  intro y hy
  change ⟪(χ : T.H), y⟫_ℂ = 0
  change y ∈ Submodule.span ℂ {ψ : T.H | ∃ w, ψ = T.word w (vac h)} at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    exact extend_words h hb hd χ hz w
  | zero => exact inner_zero_right _
  | add _ _ _ _ ih jh => rw [inner_add_right, ih, jh, add_zero]
  | smul _ _ _ ih => rw [inner_smul_right, ih, mul_zero]

variable {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V}

/-- Testing the adjoint on countably many vectors transfers a fixed identity to the entire domain. -/
theorem fixed_identity (hT : Wightman o T) (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (cd : D.Countable) (hd : Dense D) (hw : ∀ s, Wightman o (F s))
    (hp : ∀ u : Word V, Mean P (fun s => ⟪(F s).vacuum, (F s).word u (vac (hw s))⟫_ℂ)
      ⟪T.vacuum, T.word u (vac hT)⟫_ℂ)
    {n : ℕ} (c : Fin n → ℂ) (w : Fin n → Word V) (hz : ∀ ψ, combo T c w ψ = 0) :
    ∀ᵐ s ∂P, ∀ ψ, combo (F s) c w ψ = 0 := by
  haveI : Countable D := cd.to_subtype
  have ha := ae_all_iff.mpr fun a : List (ℕ × D) =>
    transfer hT hw hp (fun i => conj (c i)) (fun i => dagger o (w i)) (decode b a)
      (adjoint_zero hT c w hz _)
  filter_upwards [ha] with s hs
  intro ψ
  apply total (hw s) hb hd
  intro a
  rw [adjoint_combo (hw s), hs a, inner_zero_right]

end
end TargetReconstruction.SectorIdentity
