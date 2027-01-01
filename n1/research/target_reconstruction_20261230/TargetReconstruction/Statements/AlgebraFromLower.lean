import TargetReconstruction.Statements.MomentumFromLower

/-!
# The algebra of the two variations for all labels from the lowest ones: statements (Steps 23 (a), 27 (a), 30 (b))

`LabelLaws.algebra` and `LabelLaws.algebra_zero` are asked for *all* labels: `{δ, δ*}` translates each field, and two `δ` anticommute, up to labels whose field is zero. The notes calculate this for the lowest fields only. The rest comes from the density of these fields.
Here the two clauses are split in the same way as `Momentum` in `MomentumFromLower.lean`:

* `AlgebraOn W M d δ δstar`: the two laws for a label `v ∈ M`, beside words with labels in `M`;
* `Approximated W M`: the clause of `MomentumFromLower.lean`, for the same `M`.

`AlgebraFromLower` says that the two give both clauses for all labels, if the other clauses of `WordInputs` named below hold. It is a closed statement: no lattice, no Hilbert space. **It is not proved here, and none of its hypotheses is proved for the
fields of the notes.** It is an exchange of two clauses for `AlgebraOn`, once `Approximated` is asked anyway for the momentum. It finishes no step.

| hypothesis | source (directory `overlap_adjoint_20261205`), for `M` = the fields of dimension at most `9/2` |
|---|---|
| `AlgebraOn W M …` | Higher action, Theorem 3 (15), beside words of these fields, carried to the present functional by Older fields (10): so in the proof of Schedule symmetry, Theorem 2 (c). (15) has the flux of the momentum on the right; Older fields, Corollary 3 (a), (14) makes it the derivative. For the current multiplet alone it is Supercharge algebra, Theorem 4 (32) |
| `Approximated W M` | Schedule generation, Theorem 2 (a). **This is the hard estimate** |
| the flux, for all labels | the clause `WordInputs.flux.flux`, unchanged: Schedule symmetry, Theorem 1 (2). **Also an estimate** (Step 27 (a)); it is not reduced here |
| `PeriodicLaws`, `WordLaws`, `TargetLabels`, `derivative`, `conserved` | the clauses `periodic`, `words`, `labels`, `laws.derivative`, `laws.conserved` of `WordInputs`, unchanged |

The notes are conditional on the packets that they cite and on the estimates of November.

## The hypothesis on `M`

* **Which labels occur.** `δ α v` has the dimension of `v` plus `1/2`, so it is in general *not* in `M`, and `M` is not asked to be closed under `δ`, `δstar`, `d` or the parity. The law is assumed for the label `δ α (δstar β v) + δstar β (δ α v) - 2 ∑ …` as a whole, with `v ∈ M`. All labels
  in it are labels in `V`, since `δ α`, `δstar β`, `d μ` are maps on `V`. It is asked that the field of this one label vanishes beside words of `M`.
* **Why the notes give this.** (15) of Higher action is a law for two nested shells around a word `E` of low fields: outer flux of inner flux of `E`, in both orders, equals `a` times the derivative. It does not name an intermediate label. By the flux clause, used twice, the nested shells
  around the single field `(v,f)` are the labels `δ α (δstar β v)` and `δstar β (δ α v)`. The normalization `2` and the matrices `sigma` are those of `LabelLaws.algebra`; the number `a` of the notes is contained in the scale of the current.
* **Which `M`.** The same as in `MomentumFromLower`. The current multiplet alone would be enough for `AlgebraOn`, but its words are known to be dense only beside words of dimension at most `9/2` (Older fields, Theorem 3), and `Approximated` asks for all outside words.
* **`M = ⊤`.** Then `AlgebraOn` is the conclusion, smeared, and `Approximated` is trivial (`approximated_top`). So there is content only for a proper `M`, and a list of inputs that uses this statement has to ask that `M` is finite-dimensional.

## The flux

It enters in the form of the clause: at points, through a small box, the current at the head of the word. The proof needs it for smeared fields and smooth surfaces. The passage uses the smooth functions `pointsOf W` (`PointsFromWords`, proved), `derivative`, `conserved`, and the divergence
theorem. So `WordLaws.momentum` is a hypothesis here, through the smoothness only; it can be taken from `MomentumFromLower`, which uses no algebra.

* **`S*`.** The clause is about `S` only. The flux of `o.star J` around `v` is `o.adjointVariation (δ α) v`: reflect the box at time zero and conjugate. This uses `QuarterAngles`, which follow from the periods (`QuarterFromPeriods`, proved).
* **Several fields in one surface.** By `conserved` the flux through a surface around the fields of a word is the sum of the fluxes around the single fields. A surface around no field has flux zero.
* **`e = 0` is not used.** Neither `flux.vacuum` nor any flux at a large distance is a hypothesis. If the flux contains a number times the constant field, `V` contains a label for the constant field, as `FluxLaws.flux` says, and its own flux is zero.
  Schedule symmetry, Theorem 2 assumes `e = 0` for all its parts. In part (c) the numbers do no harm, even if `e` is not zero: a number made by the inner flux has outer flux zero; the numbers made by the outer flux are the values for the empty outside word, and their sum over the two
  orders is a multiple of the correlation of one derivative alone, which is zero by (14) of Older fields and the translations. Older fields says that (14) does not use `e = 0`. So one point is open: whether (15) of Higher action itself holds without `e = 0`. Its proof uses
  (7) of Higher projection and Theorem 1 there, and the note says "in particular `e = 0` when using the global charges". The author is asked.

## The argument, on paper

`J` is the current of `δ α` and `K` the one of `δstar β` (or of `δ β`, for the second law). Both are odd, by `TargetLabels`. Let the field `(v,f)` stand between the words `u` and `u'`.

**The nested surfaces.** Take an open `U` around the support of `f`, with compact closure; `χ₂` that is one near the closure of `U`; and `χ₁` that is one near the support of `χ₂`, with the support of `χ₁` away from `u`, `u'`. The shells are the supports of `∂χ₁`, `∂χ₂`. They are disjoint, they do not meet the
closure of `U`, and they do not meet `u`, `u'`. So a word with both shells and `u`, `u'` is an outside word for `U`, as `Approximated` asks.

**The order and the signs.** Write `δ α (δstar β v)` first as the flux of `J` through the *outer* surface around the field `δstar β v`, and then this field as the flux of `K` through the *inner* surface. Each current enters at the head and passes `u`; the parities on `u` cancel, since each occurs twice.
`K` also passes `J`, which gives a minus sign, and the exchange of `K` and `J` gives a second one. The result is

    W(u, (δ α (δstar β v), f), u') = ∑ μ ν, c μ c ν · W((J μ, ∂_μ χ₁), (K ν, ∂_ν χ₂), u, (v,f), u'),        c = weight,

and the same with `J` and `K` exchanged for `δstar β (δ α v)`. In both the outer surface belongs to the variation that acts last.

1. *The derivatives leave the field.* `W(u, (d μ v, f), u') = -W(u, (v, ∂_μ f), u')` by `derivative`, and by the translations this is the sum of the terms in which `∂_μ` falls on a field of `u` or `u'`.
2. *`v ∈ M`, `u` and `u'` any words.* The field with the label `δ α (δstar β v) + δstar β (δ α v) - 2 ∑ …` stands in the middle. Replace the fields of `u`, `u'` one after the other by words of `M` near their supports, with the middle field among the outside ones. In the limit all other labels are in `M`, and `AlgebraOn` gives zero.
3. *Any `v`.* Now the outside words are finitely many: those with the two shells, in both orders of the currents, and those of 1. One combination `E` of words of `M` in `U` replaces `(v,f)` beside all of them. Let `e₁ … e_k` be one word of `E`. Its flux through each surface is the sum over the `e_i`.
   * Both fluxes at the same `e_i`: the two orders and the derivative on `e_i` give zero, by 2.
   * Fluxes at two fields `e_i`, `e_j`: the two orders cancel. For `i` before `j` the current that goes to `e_j` passes `e_i`, before or after `e_i` has been changed. The variation is odd, `δ α (o.par v) = -o.par (δ α v)` up to null labels, by the flux and the parity of the current. So the signs are opposite.
   * The empty word: both sides are zero.
4. *At points.* The smeared correlations with the label of 3 vanish for all test functions with disjoint supports. The functions are continuous at different points, so they vanish there, which is `IsNull`.

For `algebra_zero` the same without the derivatives.

**No circle.** The proof must not use the forward cone, rotations by other angles, `RightAngles`, the stress tensor of `StressFromCurrent`, `flux.vacuum`, or the two clauses themselves. `AlgebraOn` must be proved without the clauses for all labels; in the notes it is.

This file has definitions, and one remark that the conclusion is the two clauses of `LabelLaws`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **The algebra for a label in `M`, beside words with labels in `M`**, for smeared fields with disjoint supports. The labels `δ α v`, `δstar β v`, `d μ v` need not be in `M`. -/
structure AlgebraOn (W : Word V → ℂ) (M : Submodule ℂ V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) : Prop where
  mixed : ∀ α β (u u' : Word V) (v : V) (f : Test), LabelsIn M (u ++ (v,f) :: u') → Disjoined (u ++ (v,f) :: u') →
    W (u ++ (δ α (δstar β v) + δstar β (δ α v) - (2:ℂ) • ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) • d μ v, f) :: u') = 0
  zero : ∀ α β (u u' : Word V) (v : V) (f : Test), LabelsIn M (u ++ (v,f) :: u') → Disjoined (u ++ (v,f) :: u') →
    W (u ++ (δ α (δ β v) + δ β (δ α v), f) :: u') = 0

/-- **The two clauses `algebra`, `algebra_zero` of `LabelLaws`**, for all labels. -/
structure AlgebraLaws (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) : Prop where
  algebra : ∀ α β v, IsNull G (δ α (δstar β v) + δstar β (δ α v) - (2:ℂ) • ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) • d μ v)
  algebra_zero : ∀ α β v, IsNull G (δ α (δ β v) + δ β (δ α v))

/-- **The algebra for all labels** from the one for the labels in `M`, the density of their words, and the flux of the supercurrent. The hypotheses before `M` are clauses of `WordInputs`, for `G = pointsOf W`: `periodic`, `words`, `labels`, `laws.derivative`, `laws.conserved`, `flux.flux`. -/
def AlgebraFromLower : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (W : Word V → ℂ) (p : ℕ → ℝ) (S : ℕ → Word V → ℂ)
    (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ),
    PeriodicLaws o p S → WordLaws W S → TargetLabels o o' j →
    (∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W k (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i v))
        (pointsOf W k x (Function.update u i (d μ v))) 0) →
    (∀ α, IsNull (pointsOf W) (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (j (current z y μ α)))) →
    (∀ α k (u : Fin k → V) x, Function.Injective x → ∀ i,
      Tendsto (fun r => boxFlux (pointsOf W) (fun μ => j (current z y μ (Fin.castAdd 2 α))) (x i) r x u) (𝓝[>] 0)
        (𝓝 (pointsOf W k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n))) →
    ∀ M : Submodule ℂ V, AlgebraOn W M d δ (fun α => o.adjointVariation (δ α)) → Approximated W M →
      AlgebraLaws (pointsOf W) d δ fun α => o.adjointVariation (δ α)

/-- The conclusion is word for word the two clauses of `LabelLaws`. -/
theorem LabelLaws.algebraLaws {G : Points V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ}
    (h : LabelLaws G j d δ δstar z y w) : AlgebraLaws G d δ δstar := ⟨h.algebra, h.algebra_zero⟩

end
end TargetReconstruction
