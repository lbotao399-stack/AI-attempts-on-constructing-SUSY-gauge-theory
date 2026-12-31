# From the theory of `Paper.SuperYangMills` to the mass gap: what has to be added

Tasks [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1639), [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Hope7Happiness, operator. Claude (Anthropic, Opus 5.6), author. December 2026 UTC. Route: adjoint overlap. Milestone: none.

[`GoT.gapOfTheory`](../gap_of_theory_20261227) says that a theory with the properties `GoT.SYM` has a mass gap. The target of #1639 records fewer properties.
Here the difference is written as three lists over one `T : GoT.Theory`, with an arbitrary type `T.L` of field labels
([`Lists.lean`](GapFromTarget/Lists.lean)), and two theorems ([`Theorem.lean`](GapFromTarget/Theorem.lean)):

- `joins : Target T → Steps T → Extra T → ∃ r̄, SYM (T with r̄)`,
- `gap : Target T → Steps T → Extra T → MassGap T`.

**These are implications. None of the listed properties is proved here, for the lattice theory or any other**, and there is no mass gap theorem here for SU(2) SYM.
The translation from `Paper.QuantumTheory` (Lean 4.32) to `GoT.Theory` (Lean 4.19) is not written. The sorting into three lists is a reading of the article;
Lean checks only that the lists suffice.

## 1. `Target`: recorded in the target

Spectrum in the forward cone; one invariant unit vacuum, unique up to a factor; supercharges with their adjoints, algebra, Lorentz covariance, zero on the vacuum.
Source: `IsWightman` and `Supersymmetry` in `Target.lean`. The target states the relations of the charges as forms on a domain; the list asks for operators on all smooth vectors.
The corresponding source-compatible extension from words is a separate conditional argument.

**Coordinates.** The two theories use different conventions, and a translation has to convert them (worked out in the review of #2158, not in Lean):

- `Paper`: time has index 3, `x̂ = x₃ I - Σ xᵢ σᵢ`. `GoT`: time has index 0, `mink x = x₀ I + Σ x_k σ_k`.
- So `x_GoT = (x₃, -x₀, -x₁, -x₂)` in terms of the coordinates of `Paper`, with the same matrix in `SL(2,ℂ)`. The momenta then agree without a further sign, and the
  forward cone is preserved.
- With `Q̄ = -Q*` and `a = 2` the signs of the adjoints and of the algebra agree.

What remains to be proved is that the charges, given as forms, are operators on all smooth vectors, and that their relations hold there. The target has two bilinear labels and 24 antisymmetry-reduced strength labels (66 raw labels before this relation); it does not give the larger graded field roster used here. The extension from a word core to smooth vectors is handled conditionally in [#2205](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2205), separately from the physical hypotheses.

## 2. `Steps`: in the text of the steps, not in the target

Lines are those of `paper/main.tex` at `a63d94fa7`.

| clause | step |
|---|---|
| all local fields, finitely many up to each dimension; derivatives, adjoints (`LabelSpaces`, `field_der`, `field_star`) | 14 (l. 256) |
| energy bounds, locality, translations (`field_bound`, `Locality`, `field_trans`) | 20 (l. 286) |
| rotations of every field (`LabelRotations`, `field_lor`) | 17 (l. 276) |
| the fields generate the Hilbert space (`dense`) | 20, 21 (l. 287) |
| the charges act on every field; the dimension grows by at most ½ (`variation`, `δ_dim`) | 27 (l. 324-325) |
| for each size, one localized charge acts on every field inside as the variation (`one`) | 27 (l. 324) |
| `φ̄, J̄` are the adjoints of `φ, J`; `R, Θ` are real (`mirror`); dimensions of `φ, R` | choice of the names; 23 (l. 304) for `Θ` |
| a field that acts as zero is zero (`field_injective`) | by definition of the labels |

## 3. `Extra`: the rest

| clause | source |
|---|---|
| `half`: the multiplet `R, J, Θ` of one chirality with its coefficients and one free number `r` | in words in Step 23 (l. 305); `overlap_supercharge_algebra_dec25`, Theorems 2, 4 |
| `trace_ne`: the trace of the stress tensor is not zero | in words in l. 82; same note, Theorem 3 |
| `expansion`: product of two fields at short distance, error a power of the distance in energy norms; coefficients bounded by powers, continuous, covariant | outside the 30 steps; `overlap_schedule_expansion_dec27`, Theorem 1; `overlap_schedule_operators_dec27`, Theorem 2 |
| `curl`: the curl of `J̄` is a variation of a scalar | outside; `overlap_curl_identity_dec27`, Theorem 1 |
| `rotation_trivial`: undotted rotations change a closed field by a variation | outside; `overlap_chiral_ring_relation_dec27`, Theorem 1 (a) |
| `ring`: `φ φ` is a number, up to variations, non-scalar parts and a power of the distance | outside; same note, Theorem 2 |
| `condensate`: the vacuum value of `φ` is not zero | outside; `gap_nonvanishing_dec27`, `gap_twisted_pair_dec27` |

On the lattice of #1686, `curl`, `rotation_trivial` and `ring` follow from the expansion, the multiplet, the comparison with free fields at short distance and the chiral
charge modulo four ([`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229): `curl_of_leaves`, `rotations_of_leaves`, `ring_of_leaves`). Those inputs are open there.

## What Lean derives

The other chirality of the multiplet and its number `r̄`; the algebra of the variations; dimensions of `J, Θ`; the trace equations; symmetry and conservation of `Θ`; its action
as translations on every field; `r, r̄, F, F̄ ≠ 0` from `trace_ne`; Lorentz invariance of the vacuum; cyclicity.

[`Labels.lean`](GapFromTarget/Labels.lean) repeats the proofs of `GoT/Lib/Labels.lean`: the lemmas there assume `SYM T`, here only the clauses that they use.
`OneWard` and the stress tensor equations from it are by the authors of [`overlap_stress_translation_20261230`](../overlap_stress_translation_20261230).

## Check

~~~sh
python3 n1/research/gap_of_theory_20261227/verify.py --jobs 8 --out DIR
python3 n1/research/gap_from_target_20261230/verify.py --objects DIR --jobs 8
~~~

It compares the types of `joins` and `gap` with those above. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
