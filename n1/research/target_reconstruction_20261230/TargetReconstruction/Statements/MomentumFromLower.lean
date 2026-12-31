import TargetReconstruction.Statements.PointsFromWords

/-!
# The smeared translation law for all labels from the lowest ones: statements (Step 17, `WordLaws.momentum`)

`Momentum W` asks for the translation law beside *all* labels. The notes have it from a finite calculation for the fields of dimension at most `9/2` only. The rest comes from the density of these fields. Here the clause is split in the same way:

* `MomentumOn W M`: the law for words with labels in `M`;
* `Approximated W M`: one field of any label can be replaced by a combination of words with labels in `M`, beside finitely many given words.

`MomentumFromLower` says that the two give `Momentum W`. It is a closed statement: no lattice, no Hilbert space, no fields at points. **It is not proved here, and neither hypothesis is proved for the fields of the notes.**

| hypothesis | source (directory `overlap_adjoint_20261205`), for `M` = the fields of dimension at most `9/2` |
|---|---|
| `MomentumOn W M` | Older fields, Corollary 3 (a), (14). There `Θ` is the image of the older stress tensor, of dimension at most four. No hypothesis on the vacuum energy |
| `Approximated W M` | Schedule generation, Theorem 2 (a). **This is the hard estimate**, for fields of any dimension |

Both notes are conditional on the packets that they cite and on the estimates of November. Nothing of them is proved in Lean. Packet 213 (`native_referee_source_packet213_20261231`) has the same division and the argument below on paper, with a short
piece of Lean for the last passage to the limit, which was not compiled there; it calls the density the missing analytic input.

**Which `M`.** The statement holds for every subspace. For `M = ⊤` the first hypothesis *is* the conclusion (`momentumOn_top`) and the second one is trivial (`approximated_top`). So the content is in the case of a finite-dimensional `M`, and a list of
inputs that uses this statement has to ask that `M` is finite-dimensional. This is an exchange of one clause for two; it does not finish Step 17.

## `Approximated`, compared with the note

* **Order of the quantifiers.** The finite list `L` of outside words and `ε` are given first; then comes the approximant `E`. It is the same for all words of `L`. It may depend on them. No rate is asked.
* **Supports.** `U` is an open neighbourhood of the support of `f`. The outside words have their supports outside the *closure* of `U`; all words of `E` have their supports in `U`. In the note the closure of `U` is compact and lies in `x₄ > 0`, and the
  distances are positive. This is no restriction: `U` can be made smaller, the supports are compact, and the correlations are invariant under all translations.
* **The outside words have all labels.** This is so in the note, and it is needed: the other fields of the word are replaced one after the other.
* **Both sides.** An outside word is a pair `(p,s)`, and the field stands between `p` and `s`. The note has the field at the left end, `‖[O(v;f) W] - [E W]‖ < ε`. The two-sided form follows. Split `v` and the labels of `p`, `s` into their even and odd parts;
  these are finitely many words. For `v` of a definite parity `E` can be taken of the same parity: the parity is a unitary operator for the form, so the projection of `E` makes the error no larger. (So `1` occurs in `E` only if `v` is even.) Separated fields
  commute or anticommute, so `W(p E s)` and `W(p (v,f) s)` differ from `W(E p s)` and `W((v,f) p s)` by the same sign. Last, `W(X)` is the product of `[X]` with the vacuum, whose norm is one. For the split `M` has to contain the even and the odd part of
  each of its labels; the fields up to a dimension do.
* It speaks about correlations only, not about the form. It does not mention `Θ` or any flux.

## The argument, on paper

Let `u`, `(v,f)`, `u'`, `χ` be as in `Momentum`. `χ` is one near the support of `f`, so there is an open `U` around this support with compact closure such that `χ` is one near the closure. So **the shell, the support of `∂χ`, lies outside the closure of
`U`**, and the supports of `u`, `u'` do too, since they lie outside the support of `χ`. Hence `(Θ μ σ, ∂_μ χ)` can be a member of an outside word.

1. *All labels in `M`.* The flux through the shell around a word is the sum of the fluxes around its members, and it is zero if `χ` surrounds no field. This follows from `MomentumOn` with two choices of `χ` around one field; for the word without fields it
   follows from the translations.
2. *`u`, `u'` with labels in `M`, `v` any label.* For a word `w` in `U` with labels in `M` the flux around `w` is, by the translations, *minus* the sum of the derivatives of the fields of `u`, `u'`. So the derivatives fall on the outside words **before** the
   approximation. Nothing is asked of the derivatives of an approximant. The outside words are now finitely many: the four with `(Θ μ σ, ∂_μ χ)` in front, and one for each field of `u`, `u'`. One `E` serves for all. Then move the derivatives back.
3. *All labels.* Replace the fields of `u`, `u'` one after the other, beside the two sides of the law: each time the outside words are the four with the shell and `(v,f)`, and the one with `(v,∂_σ f)`.

The translations, the linearity and the continuity in the test functions come from `PeriodicLaws` and the limit, as in `Words/Law.lean`.

**No circle.** `MomentumOn` and `Approximated` must be proved without smooth functions at points, the forward cone, rotations by other angles, `RightAngles`, or `Momentum` itself. Schedule generation, Theorem 2 (a) uses the positive form only; its Corollary 2
uses the cone and is not cited here.

This file has definitions, and two remarks on `M = ⊤`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- All labels of the word are in `M`. -/
def LabelsIn (M : Submodule ℂ V) (w : Word V) : Prop := ∀ e ∈ w, e.1 ∈ M

/-- **The smeared translation law for the labels in `M`**: `Momentum` for words with labels in `M` only. The labels `Θ μ σ` need not be in `M`. -/
def MomentumOn (W : Word V → ℂ) (M : Submodule ℂ V) : Prop :=
  ∃ Θ : Fin 4 → Fin 4 → V, ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4), LabelsIn M (u ++ (v,f) :: u') → Disjoined (u ++ (v,f) :: u') → HasCompactSupport χ →
    (∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) → (∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2)) →
      ∑ μ, W ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v,f) :: u')) = W (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u')

/-- The word can stand beside the region `U`: its fields are separated, and their supports do not meet the closure of `U`. -/
def Beside (U : Set Space) (w : Word V) : Prop := Disjoined w ∧ ∀ e ∈ w, Disjoint (closure U) (tsupport e.2)

/-- The word has separated fields with labels in `M` and supports in `U`. The empty word is allowed; it stands for the number `1`. -/
def Inside (M : Submodule ℂ V) (U : Set Space) (w : Word V) : Prop := Disjoined w ∧ LabelsIn M w ∧ ∀ e ∈ w, tsupport e.2 ⊆ U

/-- **Each field is a limit of combinations of words with labels in `M`** (Schedule generation, Theorem 2 (a); an estimate). For each field, each neighbourhood `U` of its support, each finite list of outside words `(p,s)` and each `ε` there is ONE finite
combination `E` of words in `U` that replaces the field between `p` and `s` up to `ε`, for all pairs of the list. -/
def Approximated (W : Word V → ℂ) (M : Submodule ℂ V) : Prop :=
  ∀ (v : V) (f : Test) (U : Set Space), HasCompactSupport f → IsOpen U → tsupport f ⊆ U →
    ∀ L : List (Word V × Word V), (∀ q ∈ L, Beside U (q.1 ++ q.2)) → ∀ ε > 0,
      ∃ E : List (ℂ × Word V), (∀ t ∈ E, Inside M U t.2) ∧ ∀ q ∈ L, ‖W (q.1 ++ (v,f) :: q.2) - (E.map fun t => t.1 * W (q.1 ++ t.2 ++ q.2)).sum‖ ≤ ε

/-- **The translation law for all labels** from the law for the labels in `M` and the density of their words. The first two hypotheses are those of `PointsFromWords`, without `Momentum`. -/
def MomentumFromLower : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ), PeriodicLaws o d S →
    (∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w))) →
      ∀ M : Submodule ℂ V, MomentumOn W M → Approximated W M → Momentum W

/-- For `M = ⊤` the first hypothesis is the conclusion. -/
theorem momentumOn_top (W : Word V → ℂ) : MomentumOn W ⊤ ↔ Momentum W := by
  simp [MomentumOn, Momentum, LabelsIn]

/-- For `M = ⊤` the second hypothesis is empty. -/
theorem approximated_top (W : Word V → ℂ) : Approximated W ⊤ := by
  intro v f U hf _ hU L _ ε he
  refine ⟨[(1, [(v,f)])], ?_, fun q _ => by simpa using he.le⟩
  simpa [Inside, Disjoined, LabelsIn] using ⟨hf, hU⟩

end
end TargetReconstruction
