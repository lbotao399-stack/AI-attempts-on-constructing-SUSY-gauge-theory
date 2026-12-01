# Separate internal AI review of the repeated-logarithm closure

Reviewer: ChatGPT, GPT-6 Astra Pro, agent `closure_audit`.
Author reviewed: agent `rg_closure_derivation`.
Human operator: Li Botao. Date: 25 November 2026.
Task: Issue 112, `october-pure-reproduction`.
Immediate project input: PR 113 at
`b2ba9e673f985dfd852b977a58725540593ff1a6`.
Original main input: `682f6360f0271a86f725d44f710d76970e974520`.

Reviewed document: `../derivation/absolute_sums_rg_closure.md`.
Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission`; original archive
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

## Review result and boundary

**Pass for the stated analytic reconstruction.** I read the complete note and
independently checked the parent-map count, occurrence factorials, connected
graph cancellation, actual real gas identity, positive multiplicities, and
the literal physical constants against the pinned sources. The result is a
bounded analytic reproduction plus an audit of physical suppliers. It is
not a new proof-kernel replay or an independent reconstruction of every
physical invoice, every field of `Activities.Valid`, or the surviving-history
selection.

The two nonlinear operations consume support-exponent reserves. The exact
closure statement concerns the prescribed next-scale family. The note does
not justify repeatedly applying one unchanged norm bound to arbitrary
one-step outputs.

## 1. Parent maps, graph cancellation and root normalization

The unrestricted parent-map sum in `Parent.total_fanout` is

\[
\sum_{p:\operatorname{Fin}(m)\to\operatorname{Option}(\operatorname{Fin}(m))}
\prod_i(\operatorname{children}(p,i))!
=m!\binom{2m}{m}\leq 4^m m!.
\]

This sum includes cyclic maps. `Parent.substochastic` is applied only to
ranked maps; nonranked maps contribute zero to `forestWeight`. Thus using
the unrestricted sum is a valid positive upper bound and does not apply
the tree elimination argument to a cyclic graph. The factor `m!` cancels
the denominator of the rooted forest weight, leaving the exact
`degreePrice = 4 * ballCost * gamma / delta`. The support reserve pays the
child factorials separately at every parent, including the external root.
[Parent; Weigh][parent]

`Graph.pay` takes the absolute value of the connected alternating sum.
`allowed_range` and `ranges_allowed` identify each breadth-first fiber as
an interval between its `stem` and `token`; the free-edge alternating sum
is zero unless the interval has one member. This supplies the tree bound
before the positive forest estimates are used. Equal addresses remain
distinct occurrence positions. Their incompatibility requires the
physical reflexive hard relation; `Tests` alone asserts only that each
conflict is paid by a support intersection. [Graph; Ursell][graph]

The logarithmic tuple with index `m` has `m+1` positions, with denominator
`(m+1)!`. A designated root has denominator `m!`. In
`Clusters.cluster_at`, summing all `m+1` possible root positions and
dividing by `m+1` gives exactly one logarithmic denominator. Repetitions
of the root address in other positions remain included. The union-support
exponential uses `a >= 0` and `connected_pay`; this condition is not needed
merely to define the weight, but is needed for the displayed whole-support
estimate. [Clusters][clusters]

Every finite collection of labelled forests uses a finite alphabet.
The uniform bound for all such finite subsums supplies the infinite-label
sum. After rooting at a site, the exact tail is

\[
\sum_{k=m}^{\infty}\gamma q^k
=\frac{\gamma q^m}{1-q},
\qquad
0<\frac{4(B+B+1)^4\gamma}{\delta}\leq q<1.
\]

There is no lattice-period factor in this per-site conclusion.
[Array; Forest; Clusters][forest]

## 2. Actual real logarithm and its quantifiers

The gas identity needs `Hard R`, not just `Tests R X`. Reflexivity and
`Tests` imply every support is nonempty:

\[
R(i,i)\Longrightarrow X(i)\cap X(i)\ne\varnothing
\Longrightarrow X(i)\ne\varnothing.
\]

This is exactly how `Log.price_log` supplies the `hX` argument of
`FiniteLog.absolute_at`. Without reflexivity or an independent nonempty
support assumption, a per-site bound cannot control empty-support
addresses. The corrected note now states this derivation explicitly.

The connected-component decomposition in `Coef.recurrence` gives

\[
(m+1)\operatorname{gasRow}(R,w,m+1)
=\sum_{k=0}^{m}(k+1)\operatorname{logRow}(R,w,k)
\operatorname{gasRow}(R,w,m-k).
\]

For finite alphabet and side `n`, the bound is
`(n.val)^4 * gamma * q^m`. The occurrence denominator and the site
cardinality are both correct. The interval with radius
`(1 + q^(-1))/2` reaches `1`, and its derivative series is summable because
`q * (1 + q^(-1))/2 = (q+1)/2 < 1`. The resulting differential identity
proves the exponential formula and positivity; it does not assume the
gas is already positive to open a logarithm. [Coef; FiniteLog][finitelog]

For an arbitrary alphabet, `Log.price_log` uses the directed set of
finite alphabets. The absolute gas bound

\[
\sum_s|\operatorname{value}(R,w,s)|
\leq\exp\bigl((n.\operatorname{val})^4\gamma\bigr)
\]

and the absolute logarithm bound justify both limits. This finite-volume
extensive bound is correctly distinguished from the volume-independent
per-site bound. `Absence.opens` is an exact termwise cut identity; the
missing-cluster tail and positive gas formula then give the stated
exclusion ratio without an independence assumption. [Log; Absence][log]

## 3. Full mixed catalog and all positive multiplicities

`Omissions.restore` forms one alphabet containing the forced labels and
the complete unforced cluster labels. The combined per-site budget is

\[
\frac{t e^\mu c}{1-\sigma}
+\frac{t\gamma}{(1-\sigma)(1-q)}\leq\eta.
\]

The second tree argument applies to this joint catalog, including
mixed forced/cluster attachments. It would not follow from two separate
connected-set bounds with no joint `Ready` estimate.

`Copies.Reps` retains a finite set of distinct full atom labels and a
strictly positive multiplicity at every present label. Its exact
normalization is

\[
\prod_{i\in r.1}\frac{w(i)^{r.2(i)+1}}{(r.2(i)+1)!}.
\]

`Copies.paid` obtains the needed single-label smallness from a site in
its nonempty support and the inflated `Ready` bound. Thus the geometric
upper bound for all positive multiplicities does not silently add a
separate pointwise hypothesis. `Distinct.number_weight` cancels the
numbering factorial exactly while preserving each address. `Copies.estimates`
then extracts `t^(-m)` and `exp(-mu)` from the total number of copies and
at least one forced occurrence. All its hypotheses appear in the note,
including `eta > 0`, `eta <= sigma < 1`, `A >= 0`, and positive second
support reserve. [Distinct; Copies; Omissions][omissions]

The resulting majorant permits more forced copies and removes eligibility
tests only for its upper bound. The physical amplitudes retain their tests.
As the note says, this estimate alone does not supply the exact physical
restoration identity.

## 4. Literal physical constants and source coefficients

The direct pure-gauge route uses the actual `Cash.Renewed` package:

\[
4e^{Q.\operatorname{mark}}
\bigl(Q.\operatorname{overture}e^{-Q.\operatorname{mark}}\bigr)
+\frac{4Q.\operatorname{overture}}{1-1/2}
=12Q.\operatorname{overture}
\leq20Q.\operatorname{overture}.
\]

The literal `mergeScale` is `20 * overture`, so `Bulkhead.armK` is

\[
40\,2^{-m}e^{-Q.\operatorname{mark}}
Q.\operatorname{overture}.
\]

I checked `Fire.anew`, `Bulkhead.stocks` and `Bulkhead.bulkhead` against
the claimed substitutions. The factor `40` is the source's chosen
`mergeScale` followed by the second factor `(1-1/2)^(-1)`; it is not an
optimized replacement estimate. [Fire; Bulkhead][bulkhead]

For the source-enriched route, `Bikes` supplies the numerical upper
bounds and the actual `Buy` transport. `Garden.field`, using the same
`Cash` and `Plot`, additionally supplies positivity of `pledgeA` and
`pledgeQ`. Positivity of `pledgeQ` is not a separate field of `Bikes`.
The exact available margin in the second tree budget is

\[
\left(10-\frac4{1-\operatorname{sailUp}}\right)
\operatorname{pledgeA}+6\operatorname{pledgeX}
\geq2\operatorname{pledgeA}+6\operatorname{pledgeX},
\]

because `sailUp <= 1/2`. The corrected note distinguishes the exact
margin from its lower bound. `Dreams.bright` uses copy cutoff zero,
giving `2 * exp(-mark) * pledgeQ`; the general-copy-cut expression follows
from `Omissions.restore` before that specialization. [Corral; Garden; Dreams][garden]

`Switch.Paid` provides one nonnegative bound for every subset coefficient,
with a total coefficient budget uniform over the underlying configuration
parameter, together with the coefficient model and its switching limit.
It is stronger than a scalar vacuum estimate. This alone still does not
assert all spatial derivative fields of `Activities.RegularFamily`.
[Switch][switch]

## 5. Where the support-exponent reserves are allocated

The source explicitly allocates the reserves before the calendar.
`Target.Expense` in `IssuePlan.lean` requires

\[
\operatorname{earn}+\operatorname{two}+\operatorname{one}
\leq Q.\operatorname{exp}.
\]

For any requested nonnegative output exponent `p`, `aim_budget` in `Wall.lean`
constructs a target and expense with the literal choices

\[
Q.\operatorname{exp}=p+2,\qquad
\operatorname{earn}=p,\qquad
\operatorname{one}=\operatorname{two}=1,
\qquad p+1+1=p+2.
\]

`Repeat.budgets` in `Instruments.lean` applies this construction to each stage
pair, with `(E j i).earn = t j i`, before choosing the rolls.
`Base.width` uses `Planning.waits` to purchase the corresponding register.
`Planning.walls` in `Wall.lean` consumes that same register with
`j = clock.J (m+1)` and `i = clock.J m` at the actual coupling and period.
The source-enriched `Height.asset` in `Height/Highway.lean` also records
the available headroom explicitly as `(Q.exp - Expense.earn)/2 > 0`.
[IssuePlan][issueplan], [Wall][wall], [Instruments][instruments],
[Highway][highway]

Accordingly, the input exponent `a + delta' + delta` belongs to the
newly supplied molecule inventory for that stage. The two operations
spend its reserves to obtain output exponent `a`. The physical supplier
and the purchased stage family supply the next application; the abstract
Mayer estimate does not replenish a single fixed input norm by itself.
This mapping retains all `Intake`, `Stamp`, calendar and coupling-band
conditions.

The additional `calendar_source_registry.json` and
`calendar_source_check.json` record four exact source-file identities and
16 declaration tokens, checked against `SOURCES.sha256` and the standalone
archive. They were checked with the existing `source_checks` function in
`verify_closure_audit.py`. This supplemental identity check does not alter
the 31-file warning registry or either of its independently generated
receipts, and does not certify the theorem proofs.

## Corrections resolved during review

- Immediate project input updated to PR 113 at `b2ba9e6` while preserving
  the original main pin.
- The finite-period cardinal corrected to `n.val^4`.
- Empty-support exclusion derived from `Hard.diag` and `Tests` before
  the global gas estimate.
- Repeated-address incompatibility qualified by the physical hard
  relation.
- Positivity supplied by `Garden.field` distinguished from `Bikes` fields.
- Exact source-enriched margin distinguished from its lower bound.

These corrections do not alter the principal estimates, the source
constants, the physical label families, or the Gaussian sector measure.
This signed review is an independent internal AI review, not external
human refereeing. Full compiler and endpoint acceptance remain separate
gates.

[parent]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Parent.lean
[graph]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Graph.lean
[clusters]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Clusters.lean
[forest]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Forest.lean
[finitelog]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/FiniteLog.lean
[log]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Log.lean
[omissions]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Omissions.lean
[bulkhead]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Bulkhead.lean
[garden]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Garden.lean
[switch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Switch.lean
[issueplan]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/IssuePlan.lean
[wall]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Wall.lean
[instruments]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Instruments.lean
[highway]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Height/Highway.lean
