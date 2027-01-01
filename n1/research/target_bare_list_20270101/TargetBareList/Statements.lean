import TargetBareTransport.Fixed

/-!
# The one list with one bare presentation

`OneInputs` asks the estimates on the fields of a period for every presentation `X` of the raw labels with `IsBare X mix ι`, and for words in all labels of `X`. Guo Shaoyang's `TargetBareTransport` (#2863, GPT-6.3 Astra) shows that it is enough to ask them for words of bare polynomials and for one presentation. This file writes the list in that form.

**An exchange of form. No estimate goes, and no clause is proved here.** `OneInputs` and its text stay as they are.

| clause of `OneArray` | clause of `Presented` | kind |
|---|---|---|
| `Z`, `mix`, `blocks`, `antisymmetric`, `turns` | the same | choice, exact |
| `ref`, `equivariant` | the same, and `allowed : K ref` | choice, exact |
| `null`: `NullReference`, for every `X`, along cutoffs where all words converge | `probes`: 26 directions, one marked slot, the limit of the whole cutoff sequence | **estimate** |
| `Products`, first part: every word of every `X` is bounded | `bound`: every word of bare polynomials is bounded | **estimate** |
| `Products`, second part: `ProductBounds` | `products`: the same | **estimate** |
| `comparison`, for every `X` | the same, for the one `X` | **estimate** |
| `many`, for every `X` and every limit of its words | the same bound, for the limits of bare words only; no `X` | **estimate** |
| `energy`, for every `X` | the same, for the one `X` | **estimate**, and the laws of the limit |

`P`, `even`, `estimates` and the order of the choices in `arrays` are those of `OneInputs`, word for word.

## The reference

`ref` sends a target label to a bare polynomial. In `OneInputs` it is chosen last, after `z`, `δ`, `s`, `t`, `v`. `K` says which references are allowed.
* `K := fun _ => True`: the list asks exactly as much as `OneInputs` (`AsksNoMore`, `AsksNoLess`).
* `K := fun r => r = r₀` with a fixed map `r₀`, for example the clover map `TargetBareClover.reference` of #2870: one line. This asks **more** than `OneInputs`: the forward face has to be compared with this `r₀`, for all choices of the sequences. The notes compare the forward face with the clover in this way. `equivariant` is then a fact about `r₀`.

#2870 does not fix the reference. Its `TargetBareClover.calibrated m`, the clover map followed by the average of a linear map `m` of the bare polynomials, covers every equivariant reference, and `m = id` gives `TargetBareClover.reference` (`calibrate_id`). With `m` free it writes the array clauses of `OneInputs` as an equivalence: `TargetBareClover.array_iff` for one array, `TargetBareClover.schedule_iff` for a fixed family of schedules. So `K := fun _ => True` stays the main form here. This file does not import that package.

`probes` uses only `ref (faces (unit l))`, so `ref` need not vanish on the symmetric part of `Field → ℂ`. The reference of the resulting `OneArray` is `ref ∘ faces`. It is `ref` itself only if `ref` already factors through `faces`.

## The one presentation

`X` is chosen after `Z`, `mix` and so after all sequences. This is no condition: a presentation exists for all `Z`, `mix` with `blocks`, `antisymmetric`, `turns` (`presentation`). To ask for one `X` is the weaker sentence, but it gives the clause for every other one: two presentations of the same `Z`, `mix` have isomorphic labels, and the isomorphism respects values, weights, reflection, right angles and the two limits. The groups `X.E` need not be isomorphic; only their action on the labels is carried over.

Some clauses alone are weaker or stronger than before; only the whole lists are compared.
* `bound` alone is weaker than boundedness in all labels. With `probes` it gives it.
* `probes` alone is stronger than `null`, which speaks only about subsequences on which all words converge. With the bound of all words, `null` gives it back.
* `many` alone speaks about limits that need to exist for bare words only, so about more limits than `OneArray.many`, and bounds fewer words. With `probes` the two agree.
* No clause becomes uniform in the period that was not so before: the constants in `bound` depend on the period and on the word.

## Premises

`IsCutoff P.c` and `0 < P.p i` are the fields `cutoff` and `period` of `Energy.Schedules`. Nothing else is needed.

## Circles

A proof of `probes`, `bound` or `many` must not use right angles, rotations or the cone of the limit theory, nor anything derived from `LimitData`. The rules in the header of `OneInputs` stay in force for the other clauses.
-/

noncomputable section
namespace TargetBareList
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap ComplexConjugate

/-- Allowed maps from the target labels to the bare polynomials. -/
abbrev References := ((Field → ℂ) →ₗ[ℂ] Bare) → Prop

/-- **The array of the list, with one presentation.** All fields from `probes` on are open. -/
structure Presented (K : References) (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) where
  Z : ℕ → ℕ → Matrix Field Field ℂ
  mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare
  ref : (Field → ℂ) →ₗ[ℂ] Bare
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  antisymmetric : ∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k
  turns : ∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)
  equivariant : Equivariant ref
  allowed : K ref
  /-- The one presentation. It exists for all data above. -/
  X : RawArray p N Z
  ι : Bare →ₗ[ℂ] X.R
  bare : IsBare X mix ι
  /-- **ESTIMATE, not proved.** The forward face minus its reference, in one place of a word, tends to zero, for 26 directions. -/
  probes : TargetBareTransport.probes p N c β Z mix ref
  /-- **ESTIMATE, not proved.** Each word of bare polynomials is bounded in the cutoff. -/
  bound : TargetBareTransport.bareBound p N c β mix
  /-- **ESTIMATE, not proved.** Products of target labels, with one order of the seminorms for all periods. -/
  products : ProductBounds c p N β Z
  /-- **ESTIMATE, not proved**, for whole words (#2589). -/
  comparison : ∀ m, Nonempty (X.WordComparison c β m)
  /-- **ESTIMATE, not proved.** -/
  many : ∀ φ T, StrictMono φ → TargetBareTransport.bareLimit p N c β mix φ T → TargetBareTransport.many p T
  /-- **ESTIMATE, not proved**, and the laws of the limit where the energy density is not positive. -/
  energy : TargetBareTransport.energy X c β e

/-- **The one list with one bare presentation.** `Q` is room for the clauses of the gap. -/
structure BareListInputs (K : References)
    (Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, Presented K c p N β e → Prop) where
  P : Energy.Schedules
  even : ∀ i, ∀ᶠ n in atTop, Even (P.n 0 i n).val
  estimates : P.Estimates
  /-- **NOT proved.** The construction of the fields for the schedule `0`. -/
  arrays : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
    ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ), (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
      ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
        (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
        ∃ a : Presented K P.c (fun m => P.p (q (s (v m)))) (fun m n => P.n 0 (q (s (v m))) (c (z (t n)))) (fun m n => (P.b 0 (q (s (v m))) (c (z (t n))) δ).re) e, Q a

/-- **Closed: the new list asks no more than `OneInputs`**, for the same schedules, if the reference there is an allowed one. For `K := fun _ => True` the condition on `ref` is empty. -/
def AsksNoMore : Prop :=
  ∀ (K : References) (I : OneInputs fun a => a.Products ∧ K a.ref), ∃ J : BareListInputs K fun _ => True, J.P = I.P

/-- **Closed: the new list gives `OneInputs`**, for the same schedules and every `K`. -/
def AsksNoLess : Prop :=
  ∀ (K : References) (J : BareListInputs K fun _ => True), ∃ I : OneInputs fun a => a.Products, I.P = J.P

/-- **The root from the new list.** Conditional. No other premise. -/
def RootFromBareList : Prop :=
  ∀ K : References, Nonempty (BareListInputs K fun _ => True) → Paper.SuperYangMills

end TargetBareList
