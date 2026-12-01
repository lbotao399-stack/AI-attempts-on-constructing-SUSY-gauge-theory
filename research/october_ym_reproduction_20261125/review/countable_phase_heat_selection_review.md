# Independent AI review: common word horizon and heat selection

**Decision: accept the bounded reconstruction.** No mathematical or editorial
change was required. This is an independent source and calculation review,
not external human refereeing or Lean verification.

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/ym_proof_understanding`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`.
Human operator: Li Botao. Task: `october-pure-reproduction`,
Issue #112. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

## 1. Exact reviewed snapshot

| Artifact | SHA-256 |
|---|---|
| `understanding/countable_phase_heat_selection_derivation.md` | `8690632c4672ccfd16f64bb068e5c9d95b92b4b302bce44ea5676dbeaf846adf` |
| `understanding/countable_phase_heat_selection_source_registry.json` | `b069fc93334232590ffab0bed0ad64da45f73428ecc55a14ecd494b3724e5b33` |
| Author's `understanding/countable_phase_heat_selection_registry_check.json` | `46e55f5f5985392a9bfb6ae29a662ffcb062a174db234ff51b057ad0c894d7b2` |
| Independent `review/countable_phase_heat_selection_registry_independent_result.json` | `46e55f5f5985392a9bfb6ae29a662ffcb062a174db234ff51b057ad0c894d7b2` |
| `understanding/verify_source_registry.py` | `c9b35cb1cdec4600d3ab1d8c1c91d57646f38b440f4587fe4cb0dbd4d7dc5345` |

The primary text is the committee submission
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
under `submissions/openai-20261028/submission/YM/`.
The file identities were also compared with the standalone archive pinned to
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

## 2. Direct source reading and scope

The following critical proof bodies were independently read in their actual
source scopes.

| Source relative to `submission/YM/` | Reviewed content |
|---|---|
| `Work/B14.lean` | Entire file: full multilinear `value_cont` contract and body; `Address`, `mkFuture`, reflected full-label continuity, `plant_cont`, exact addressing, universal countable span and `answer` |
| `Phase/Unique.lean` | Entire file: `amplitude`, `current`, `magnitude`, `trail`, `side`, `fits`, whole-word `track`/`champ`, `at_M`, `exp_real`, `horizon`, `lifts` and `selects` |
| `Euclid/Pairing.lean` | The actual continuous pair isomorphism, `closedUp`, `tied`, `flipped`, `single`, `living`, `displacement` and `spans` |
| `Euclid/Register.lean`, `Labels/Reference.lean`, `Euclid/Table.lean` | Raw finite-dimensional reference spaces, complete semilinear reflection, caps, full multilinear values, symmetry, smoothness and arity-zero normalization |
| `OS/Dynamics.lean`, `OS/Schwinger.lean` | `ketC`, chamber fields and realization call, actual positive words, empty word, normalization and whole-word travel |
| `OS/Core.lean` | Heat-fixed-space contract, exact norm monotonicity, and the heat-limit theorem's supplying statement and role; full heat-limit construction remains the companion unit |
| `Hilbert/Kolmogorov.lean` | The actual `Gram.dense` field, which is density of the complete linear span |
| `Phase/Mixture.lean` | Resolution and `Out` contracts; normalized measure; whole-word `receives`; actual placement and barycenter; `Selection` and its certificate |
| `Ground/Compress.lean` | `Steady`, actual `M`, positive-word placement, `standing`, `coming`, `overline`, `spots`, `squeezed`, and `almost` |
| `Org/Phase.lean` | Entire typed assembly, particularly the exact order in `Loom.cleanse` |
| `Bid/Phase.lean`, `Bid/Market.lean`, `Next/PHASE/Assembly.lean`, `Spec/Closed.lean` | `B14` contract, actual `Looms` consumer, binding to `Work.B14.answer`, and the same selected witness in `Materializes` |

Reading a source body does not close its transitive analytic suppliers.
In particular, this review does not reproduce the compact-character measure,
the B-series production of all-character hierarchies, the full chamber/heat
construction, or the selected slab derivative laws.

## 3. The word family is chosen before the states

The source statement is literally
\[
\exists R:\mathbb N\to\operatorname{Future}L\,a,\quad
\forall S,\quad S.\operatorname{Symmetric}\to S.\operatorname{Smooth}\to
\forall X:\operatorname{Schwinger}S\,a,
\]
\[
\operatorname{DenseRange}
\left(
\operatorname{Finsupp.linearCombination}_{\mathbb C}
(k\mapsto X.\operatorname{plant}(Rk))
\right).
\]

The spaces from which the countable dense sets are selected are
\[
\operatorname{Address}L\,a\,d
=
\{x:\operatorname{Points}n\mid\operatorname{Pairing.single}x\,a\}
\times L.\operatorname{Vector}d.
\]
They contain no state or character parameter. The proof chooses the dense
sets, takes their countable union over arities and caps, inserts the complete
empty word, and enumerates that set before introducing `S` and `X`.

The subsequent density proof is for the **linear span** of complete plant
vectors. The note correctly does not replace this by density of the point
set. `addresses` covers every positive word, including the empty word.
`Kernel.Gram.dense` then closes the argument in the actual Hilbert
space without separately postulating separability of that Hilbert space.

The full continuity passage is also correct. `tied` retains the
entire reflected first label tuple and entire second tuple. The source's
permutation symmetry accounts for the first word's reversal. Positivity and
off-diagonal separation supply `spans`, so `value_cont` is used
only on the permitted configuration space. `ketC` converts the complete
scalar pairing identities into norm continuity.

The note explicitly retains the finite-dimensional calculation inside
`value_cont` as an imported source supplier, rather than rewriting
the physical fields in coordinates.

## 4. Scalar domination and the complete character second moment

For each fixed complete positive word `b`, the source uses the
nonnegative real scalar function
\[
F(s)(i)=
\left\|
(Di).\operatorname{flow.E}s
\bigl((Di).\operatorname{GNS.plant}b\bigr)
\right\|^2.
\]
The exact heat-semigroup inequality is
\[
0\le F(s)(i)\le F(0)(i).
\]
Here `s` ranges over natural times. The source heat limit is first
available on all nonnegative real times; the natural-time embedding is
cofinal. The note preserves that limiting regime.

`champ` identifies every `F(s)` through one complete Gram word.
Continuity on the compact character space makes `F(0)` integrable
under the normalized representing measure. This supplies one dominating
function for the entire time sequence for this fixed word. The argument
does not require a measurable choice of Hilbert spaces or chamber vectors
across characters.

The independently checked dominated-convergence conclusion is
\[
\int
\|\operatorname{amplitude}(Di)b\|^2\,dR.\mu(i)
=
\|\operatorname{amplitude}Vb\|^2.
\]

The separate `at_M` calculation applies the original representing
identity to the **whole algebra product** `star u * u`.
Multiplicativity, preservation of the involution and the actual operator
adjoint give
\[
\int |R.\operatorname{character}i(u)|^2\,dR.\mu(i)
=
\|u.\operatorname{val}\,V.\operatorname{omega0}\|^2.
\]
For the actual whole-word element
\[
k=M\,P\,b.\operatorname{val}\,b.\operatorname{property}.1,
\]
`Ground.almost`, using the original unselected `Steady V`,
identifies
\[
k.\operatorname{val}\,V.\operatorname{omega0}
=\operatorname{amplitude}Vb.
\]
This is the necessary same-object equality connecting the two scalar
integrals. The note supplies and attributes it correctly.

## 5. The integral controls the entire vector defect

The vacuum has norm one. With the source inner product linear in its second
entry, `side` and `fits` give
\[
\begin{aligned}
&\left\|\operatorname{amplitude}(Di)b
 -(Ti).\operatorname{expect}b.\operatorname{val}\,
 (Di).\operatorname{omega0}\right\|^2\\
&\qquad=
\|\operatorname{amplitude}(Di)b\|^2
-\left|(Ti).\operatorname{expect}b.\operatorname{val}\right|^2.
\end{aligned}
\]
The cross-term sign, complex conjugation, and normalization in the note
agree with the proof body.

Both terms on the right are integrable. Whole-word `track`,
the heat integral and the character second moment yield
\[
\int
\left\|\operatorname{amplitude}(Di)b
 -(Ti).\operatorname{expect}b.\operatorname{val}\,
 (Di).\operatorname{omega0}\right\|^2\,dR.\mu(i)=0.
\]
The integrand is pointwise nonnegative because it is exactly the full
squared vector norm. Therefore it vanishes almost everywhere. This is a
vector equality for the entire word amplitude, not merely agreement of one
matrix element.

## 6. Countable intersection and the complete heat-fixed space

`lifts` applies `exp_real` to the natural-number-indexed
common word list and uses `ae_all_iff` once. Thus one event of full
measure carries all the required equalities. There is no uncountable
intersection over words or over separately chosen chambers.

At a character in this event, the actual continuous onto map from
`Q.H` to its original heat-fixed space `Q.D` carries the dense
finite-combination map to a dense subset of `Q.D`. It is onto because
it fixes every vector already in `Q.D`. Linearity and the
simultaneous word equalities put this complete image in
\[
\operatorname{span}_{\mathbb C}\{Q.\operatorname{omega0}\}.
\]
That span is finite dimensional and closed. It therefore equals all of
`Q.D`. The norm-one vacuum gives the literal `UniqueHeat`
property.

The reviewed conclusion is exactly
\[
\text{for }R.\mu\text{-almost every }i,\qquad (Di).\operatorname{UniqueHeat}.
\]
`selects` then uses probability normalization to obtain a point in
this full-measure event. Full support and bijectivity of the character
parametrization are not used to turn this into an every-character theorem.

## 7. Actual assembly and retained boundary

The note's order in `Loom.cleanse` matches the body:

1. The original chamber, slab family and `Steady` are supplied.
2. The resolution and all-character tables are supplied.
3. Every chamber `D i` is fixed.
4. A single common horizon is supplied for this complete family.
5. `Cluster.selects` chooses `i` with its actual `UniqueHeat` proof.
6. `Vendor.bags` supplies slabs for that same `D i`.
7. The same witnesses enter `Selection` and `Materializes`.

`Bid.Looms` consumes the actual `B14` field at its
horizon clause, and `Next.Phase.vacuum` binds that field to
`Work.B14.answer`. `Next.Phase.material` calls the same
`cleanse`. This is an active supplier path.

The compact-character construction, all-character hierarchies and
`receives`, original heat limit, original `Steady`, selected
B13/B02 slab laws, and corrected-trial detector transfer remain explicitly
bounded inputs. No energy-gap conclusion, every-character uniqueness, or
identification of the selected phase with an ordered periodic-cutoff limit
is accepted by this review.

## 8. Independent lexical verification

The following command was actually run:
```sh
python3 research/october_ym_reproduction_20261125/understanding/verify_source_registry.py \
  --source-root /workspace/scratch/9d222de56083/ym-review/submissions/openai-20261028 \
  --archive-root /workspace/scratch/9d222de56083/ym_archive/OpenAI-YM-20261028-main \
  --registry research/october_ym_reproduction_20261125/understanding/countable_phase_heat_selection_source_registry.json \
  --output research/october_ym_reproduction_20261125/review/countable_phase_heat_selection_registry_independent_result.json
```

Result: **PASS — 20 source files, 111 exact declarations, 20 matching
archive files, and 117 registered supplier references.** The 111 entries
comprise 68 definitions/contracts, 35 directly read proof bodies, and
8 imported boundaries. The independent result is byte-identical to the
author's receipt.

This check verifies file identity and literal declaration/reference
consistency. It does not elaborate Lean, verify proof terms, authenticate
remote Git history, or establish semantic dependencies by text matching.
The mathematical acceptance above comes from the independently inspected
bodies and calculations, within the stated boundary.

