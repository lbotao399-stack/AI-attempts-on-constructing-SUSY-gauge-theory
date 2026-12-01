# Independent review: exact forced-density restoration

Task [#112][task], `october-pure-reproduction`.
Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, agent `identify_october_source`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, agent `root`.
Date: 25 November 2026.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

**Decision: accepted after the three source-domain clarifications
recorded below.** The signed calculations, multiplicities, support
tests and normalizations required no correction.

## 1. Accepted snapshot and independent receipt

| Artifact | SHA-256 |
|---|---|
| `understanding/forced_scalar_restoration_derivation.md` | `28603d8b3a641183888e4215e90950a269e5af8ea11020803779ea3df638f12e` |
| `understanding/forced_scalar_restoration_source_registry.json` | `0874e86ac3b3457e9d6e81ab0f06b1e8e081cc9399d270b1b54c3bddfc5b91e3` |
| Author receipt `understanding/forced_scalar_restoration_source_registry_check.json` | `3826afcd253c28ee731904ba6c07c0e8de20dac8573c7413c084bb7c59437e0f` |
| Independent receipt `review/forced_scalar_restoration_registry_independent_check.json` | `3826afcd253c28ee731904ba6c07c0e8de20dac8573c7413c084bb7c59437e0f` |

The original reviewed draft hash was
`95a554b5e5671b5409b47123e52c4e80f5a825b56927e500343479a25e318353`.
The source registry and its receipt were unchanged by the scope edits.

The independent checker passed **21 files, 264 exact declarations,
21 original-archive comparisons and 78 supplier references**.
The recorded author inspection categories are 122 definitions/contracts,
140 direct proof bodies and two explicitly imported contracts from the
earlier Mayer unit. The checker verifies identity, exact declaration
location and referential integrity. It neither executes Lean nor proves
that a supplier edge has the stated mathematical meaning.

The source pins are:

- `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
  `submissions/openai-20261028/`.
- `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

## 2. Reading scope and corrections

I read the complete note and the complete source files
`CONNECTED_LOG_IDENTITY/Words.lean`, `LogAction.lean`,
`Covered.lean`, `Exponential.lean`, `Repeats.lean`,
`Merge.lean`, `Prices.lean` and `Emitter.lean`,
together with complete `ABSOLUTE_SUMS/Absence.lean` and
`ALL_FIELD_PRERESET_ATLAS/Entry.lean` and `Scroll.lean`.

I checked the relevant `Ready`, `currency`,
`degreePrice`, `Ac.Hit` and `coverNumber` definitions,
the actual `Rep.exponent` and `Rep.eval` definitions,
the original activity admissibility/additive/gas definitions, and
`Snip.all_white` with the flag and positive-threshold interfaces.

The following corrections were reported to the author, approved,
and applied before acceptance:

1. The first statement of `Restore.output_eq` now explicitly
   includes \(a\geq0\), separately from `Ready`. The latter
   contract alone does not impose this sign on \(a\).
2. The `PreAtlas.Scroll` application now introduces
   `p : BudgetPoint` and its countable alphabets. The
   `recant_names` and `wellLit` claims now explicitly take
   `hx : OriginalLight p M F`, a separate premise from
   the numerical `Negative` receipt.
3. The encoded `Emit.insert`/`recovers` application now
   retains countable alphabets and nonempty original inventories
   \(I\,i\subseteq Y\,i\). These are needed by the source
   decoder and actual `ForcedAddress` data. The abstract
   `Restore.output_eq` statement still permits empty inventories.
   The `recovers` statement also retains its nonempty unforced
   supports and three summability premises.

The derivation therefore keeps the abstract restoration theorem and
the stronger encoded application at their respective domains.

## 3. Signed scalar compensation at the actual flag set

I checked the full `masked_term`, `forces_reach`,
`entry_terms`, `takeBack_summable`, `regular_abs`,
`scalar_bill` and `output_eq` bodies.

The source uses the same numbered cluster throughout. On its complete
footprint disjoint from \(D\),

\[
\mathrm{regular}\,X\,u\,v\,i=-\mathrm{raw}\,X\,u\,i+v\,i,
\qquad
\mathrm{takeBack}\,X\,D\,u\,v\,i=-\mathrm{raw}\,X\,u\,i.
\]

On a footprint meeting \(D\), its masked raw value is zero while
the attached correction is exactly \(-v\,i\).
The first branch pays omitted healthy clusters incident to the
forced union; the second compensates the unmasked extracted scalar.
The note preserves both signs. [Actual branch proofs][logaction]

For an admissible forced family, every flag belongs to an actual
inventory owner. Thus a cluster meeting \(D\) necessarily meets the
complete forced union. This is the precise hypothesis needed for

\[
\begin{aligned}
&\mathrm{entry}\,Y\,(\mathrm{Z}\,X)
  \,(\mathrm{takeBack}\,X\,D\,u\,v)\,A\,i\\
&\qquad=
-\mathrm{Gas.missing}\,X\,\left(\bigcup_{j\in A}Y\,j\right)
 (\mathrm{good}\,X\,D\,u)\,i
-\mathrm{scalarBad}\,X\,D\,v\,i.
\end{aligned}
\]

A healthy cluster may still meet a forced support away from the
flags. Its signed omission remains present in this identity.
[Incidence and exact compensation][logaction]

The source local \(c=\sum_i\mathrm{scalarBad}\,X\,D\,v\,i\)
then gives, for every forced family including those failing
\(\mathrm{Records}\),

\[
\mathrm{residual}\,A=\exp(c)\,\mathrm{paid}\,A.
\]

Combining this with `scalar_bill` produces the accepted exact factor

\[
\exp\left(\sum_i v\,i-\sum_i\mathrm{addi}\,i\right).
\]

The full forced or covered gas may have either sign or vanish.
No logarithm or division by that gas appears. The positivity used in
`Covered.exclusion` is the positivity of the unforced bulk
exponential. [Closing restoration proof][logaction]
· [Unforced bulk and covered sum][covered]

## 4. Absolute sums and the two support geometries

The `setSplit` equivalence keeps forced/forced,
unforced/unforced and cross disjointness. The exact `split_term`
therefore cuts the unforced activities against the complete union
of the selected forced supports.

I checked `gas_absolute`, `joint_absolute`,
`ready_absolute`, `unforce` and `exclusion`.
Their order of mathematical dependence is retained in the note:
the absolute address series pays the absolute finite-subset product
series; this pays the full split gas and permits summing over the
unforced alphabet. The residual's absolute sum is recovered using
the strictly positive bulk exponential. [Complete splitting proof][covered]

The complete `Absence.opens` proof zeros an actual tuple factor
when a cluster meets the removed set. Repeated occurrences remain
numbered. `missing_tail` applies the site-hit bound to every
site of that removed set, retaining its exact cardinality:

\[
\sum_{i:\,m\leq i.1}
 |\mathrm{missing}\,X\,Y\,w\,i|
\leq |Y|\,\gamma q^m(1-q)^{-1}.
\]

The cut/unrestricted gas ratio consequently retains the signed
omitted-cluster sum. Its upper and lower bounds follow only after
taking its absolute value. [Complete omission proof][absence]

For the reconnection stage, I checked `checked`,
`legal_factors`, `old_inside`, `bill_parts`
and `merge`. The original predicates use \(Y,X0\);
connected components use the possibly larger supports \(Y1,X\)
under the stated inclusions. Enlarging the reconnection supports
does not replace the original forced exclusions. The actual
`Restore.output_eq` application uses equality of each old/new
pair of supports. [Both geometry roles][merge]

## 5. Multiplicities, factorials and the output family

The complete `Exponential` proof first establishes absolute
finite products of the positive-multiplicity exponential series,
then the finite-key sum, then the full sigma-type sum.
For the actual source \(\mathrm{Reps}\) data,

\[
\mathrm{manyW}\,w\,r
=\prod_{i\in r.1}
 \frac{(w\,i)^{r.2\,i+1}}{(r.2\,i+1)!}.
\]

Thus one inverse factorial belongs to each selected key's
multiplicity. The empty key set contributes one. There is no
additional factorial on the finite set of distinct keys.
[Full absolute exponential proof][exponential]

I checked `join` and `unjoin`, both inverse identities on
`Singles`, `join_pay`, the complete `detonate`/
`consolidate` reconstruction, and `many_parts`.
Nonempty elementary supports ensure that an address cannot be present
in two disjoint connected components. Each address therefore retains
its original count and its entire factorial in exactly one component.
The complete `repeat_owned` union preserves the inventory.
[Repeated component proofs][repeats]

The `charged_absolute` receipt dominates every legal or
inventory-tested term by the absolute repeated exponential. The
component decomposition transfers this receipt before the final
output series is used. `old_inside` proves that every legal
nonempty component has an original forced address. Restricting to
`Species'` removes only terms already zero outside that subtype.
The final local flag test is justified by the exact inventory theorem;
it is not an extra restriction on an admissible family.
[Output merger and reindexing][merge] · [Inventory identity][words]

## 6. Quantitative bounds and the actual identity value

I checked all of `Prices.lean`. The two unforced/forced hit
exponents remain \(a+\delta\) and \(a\), respectively.
With their nonnegative signs, the source cover weights are at least
one, giving the literal finite-volume factor \((n.\mathrm{val})^4\).
The logarithmic envelope retains
\(\gamma(1-q)^{-1}\). There is no second forced smallness threshold
in the fixed-period `Price.output` identity.
[Exact budgets][prices]

The source `Price.caps` charges one
\(\mathrm{logPrice}\) to each \(\mathrm{takeBack}\) branch,
since they are alternatives at the same address.
The regular value and the identity scalar are two terms, so their
healthy anchored envelope has the separate exact factor two.

The physical scalar choice in `Scroll.star` is exactly

\[
\mathrm{raw}\,M.X\,\bigl(j\mapsto F.u\,j\,1\bigr)\,i.
\]

I checked `priceStar` and its `all_white` input.
At the identity configuration every whole plaquette word is the
identity, its chord is zero, and the positive threshold excludes
every flag. This establishes the actual healthy input required by
the numerical `Negative.soft` receipt.
[Actual scalar and bound][scroll] · [Identity-configuration proof][leads]
· [Exact flags and threshold][masks]

The numerical `Negative` and structural `OriginalLight`
roles now remain explicit. The `wellLit` proof takes the
complete product of all tuple factors, expands its support to the
full cluster union, and then applies its constant coefficient,
identity value and anchor divisor. It does not infer this regularity
from a bound on masked values.

## 7. Two distinct normalizations

The `Emit.Anchors` denominator is the cardinality of the
root-label support, \(X(z.2\,\mathrm{none})\).
I checked `splits`, `norm_share` and
`pays_every`. They give exactly

\[
\sum_{i\in X(z.2\,\mathrm{none})}
 \frac{w\,z}{|X(z.2\,\mathrm{none})|}
=w\,z,
\qquad
\sum_{i\in X(z.2\,\mathrm{none})}
 \left|\frac{w\,z}{|X(z.2\,\mathrm{none})|}\right|
=|w\,z|.
\]

The full output support is still \(\mathrm{Z}\,X\,z\).
The proof does not choose a distinguished site of a winding
support. [Exact sharing and full support][emitter]

The later scalar in `Emit.insert` instead divides by the
entire physical site's cardinality. The original `Rep.exponent`
multiplies it back:

\[
\frac{B+\sum_i v\,i}{\mathrm{Fintype.card}(\mathrm{Site}\,n)}
\,\mathrm{Fintype.card}(\mathrm{Site}\,n)
=B+\sum_i v\,i.
\]

I checked `earned_eq`, `additive_series`,
`gas_distance` and the full `recovers` body against the
original activity and representation definitions. Zero padding and
the address equivalences preserve both the actual gas and the
complete additive sum. The path-channel term stays
\(-R.\mathrm{inChannels}\,c\,p\,\beta\,V\).
[Encoding and representation equality][emitter]
· [Original exponent][history] · [Original gas and additive terms][activities]

## 8. Accepted boundary

This acceptance covers the exact signed fixed-configuration restoration,
its absolute sums, old/new support discipline, repeated component
reindexing, actual identity scalar and both normalizations.

It leaves the numerical `Negative` suppliers, original unmasked
regularity, Gaussian/Haar locality, source derivatives and calibrated
history as independent obligations. The note explicitly separates the
active forest-averaged physical route from this generic identity.
I have not certified the separate forest-averaging derivation in
this review.

The earlier repeated Mayer unit supplies the connected-log convergence
and signed unforced gas/log theorem. Their full transitive suppliers
were not re-audited here. The official compiler replay remains
separate from this source review.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[logaction]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/LogAction.lean
[covered]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Covered.lean
[absence]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Absence.lean
[merge]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Merge.lean
[exponential]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Exponential.lean
[repeats]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Repeats.lean
[words]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Words.lean
[prices]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Prices.lean
[scroll]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/ALL_FIELD_PRERESET_ATLAS/Scroll.lean
[leads]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/SectorNext/RECONNECTED_LOCALITY/Leads.lean
[masks]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean
[emitter]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Emitter.lean
[history]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean
[activities]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Activities.lean

