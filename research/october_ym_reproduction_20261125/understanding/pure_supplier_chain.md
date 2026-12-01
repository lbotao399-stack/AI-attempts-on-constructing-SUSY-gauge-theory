# Pure Yang–Mills: from an admissible step to the constructed continuum family

Task: [#112, `october-pure-reproduction`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112). Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `ym_proof_understanding`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`. Route: the October **pure-gauge** construction. Existing milestone interfaces: C15–C18 and D01–D12; no milestone change is requested.

This note reads the unchanged source in `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, package `submissions/openai-20261028/`. The original submission is also archived at `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The accompanying registry records the exact files and declarations inspected. Its checker checks bytes and declaration tokens; it does **not** run Lean or certify an analytic proof.

**Result of this reading.** The pure construction supplies the hypotheses of its conditional coupling-reset service through a separate physical-output construction. In particular, `Machine.packet` constructs both `Income` and `Remainder` from the same actual integral, the same activity family and its quantitative bounds. A full history is then selected with these properties retained. The fixed-volume continuum argument uses a Cauchy theorem for actual renormalized correlations, followed by a separate infrared extraction and character-phase construction. The declarations implementing these transitions are identified below.

This is an interface-level source audit. It does not claim an independent derivation of every estimate in the transitive dependency closure. The remaining reading frontier is explicit in Section 8. The compiler replay is recorded separately in this packet's `replay/` directory.

## 1. The finite object and the exact activity class

The source uses a four-dimensional periodic lattice with compact group-valued links. `C : Family G` fixes its spacing, periods, local sections and renormalization prescription. `N` is the refinement index; `p` is the physical-period index. The exact geometric identity is

\[
C.S.a\,N\;(C.side\,N\,p).val=(C.S.period\,p).val,
\qquad C.S.a\,0=1.
\]

The normalized Wilson law and the finite moments are identified under an actual measurable link reindexing in `YMLGTBridge.law_preserving`, `Acceptance.finite_law_on_family` and `YangMills.moment_eq`. The representation dimension in that bridge is `g.n + 1`; it is neither the Lie algebra dimension nor the rank. The source's coefficient multiplies the energy whose face contribution is `1 - Re Tr(U)/(g.n+1)`. The compared `lgt` coefficient multiplies `(g.n+1) - Re Tr(U)`, hence

\[
\beta_{\mathrm{submission}}=(g.n+1)\beta_{\mathrm{lgt}}.
\]

This is the conversion between those **two specific action definitions**. It does not say that a separately normalized Wilson action in the supersymmetric repository has coefficient half as large. [Exact finite-law and scale example][lattice-example]

An intermediate density is `R : RG.Rep G n`. Its fields are `path`, `clip`, `activities`, `p`, `beta`, `v`. Its defining equality is

\[
R.\mathrm{eval}(U)=
\exp\!\left(
R.v\,|\mathrm{Site}\,n|
-R.\mathrm{path.inChannels}(R.\mathrm{clip},R.p,R.\mathrm{beta},U)
-R.\mathrm{activities.additive}(R.p,U)
\right)
R.\mathrm{activities.gas}(R.p,U).
\]

`R.Lawful` requires both path bounds and `R.activities.Valid`. The latter is a package of regularity, locality, gauge symmetry, labelled lattice symmetry and absolute summability. It is stronger than a pointwise bound on the density. [Definitions of the representation][history]

The regular and forced activities retain their complete lists of local addresses. `p : BudgetPoint` fixes the derivative order, weighted-direction power, support exponent, cover size and field threshold. For a support `P` and a nonnegative coefficient `c`, the literal support weight is

\[
p.\mathrm{mass}(P,c)
=\exp\bigl(p.\mathrm{supportExponent}\,
\mathrm{coverNumber}(p.B,P)\bigr)c.
\]

`EBound` sums these weights at the regular activity's anchor. `KBound` sums at every site contained in each forced support. In both cases `SumBudget` contains **three** requirements: nonnegativity, summability, and the bound on the sum. The regular bound controls all left-link derivatives through `p.order` on the specified healthy domain. Forced coefficients have a global supremum bound and exact flag eligibility. Their inspected support includes the faces needed to read their flags. [Activity definitions][activities] · [Support and derivative bounds][masks]

The forced gas is the sum over finite collections with pairwise disjoint supports and whose inventories cover the actual bad flags exactly. Thus the all-good identity

\[
\mathrm{flags}(p.\mathrm{threshold},U)=\varnothing
\quad\Longrightarrow\quad
R.\mathrm{activities.gas}(p,U)=1
\]

is proved as `Activities.gas_one`. Large-field terms remain in `eval` away from the all-good domain.

The calendar fixes its hatted coupling independently of the coupling selected by shooting. The following are **definitions**, with the source's identifiers:

\[
\begin{aligned}
\mathrm{hatBeta}(m)&=\mathrm{bar}
 +G.\mathrm{slopeConstant}\,\mathrm{schedule.scale}(m),\\
\mathrm{hatCoupling}(m)&=\frac1{\sqrt{\mathrm{hatBeta}(m)}},\\
\mathrm{monitor}(m)&=
 \exp\!\left(\log(\log(\mathrm{hatBeta}(m)))^2\right),\\
\mathrm{coverSize}(m)&=\left\lceil\log(\mathrm{hatBeta}(m))^2\right\rceil,\\
\mathrm{threshold}(m)&=
 \mathrm{hatCoupling}(m)\,\mathrm{monitor}(m),\\
\mathrm{allowance}(m)&=\mathrm{hatCoupling}(m)^{11/5},\\
\mathrm{forcedAllowance}(m)&=
 \exp\!\left(-\mathrm{monitor}(m)^{1/5}\right).
\end{aligned}
\]

The incoming actual coupling is admitted in

\[
\left[\tfrac12\mathrm{hatBeta}(m+1),\,
2\mathrm{hatBeta}(m+1)\right].
\]

`Lives` additionally retains the exact path, budget, clip, lawful activity class and recipe predicate. A one-step result is initially **band-free at output**. The construction selects histories that survive in the necessary bands; arbitrary admitted one-step outputs are not asserted to stay in the next band. [Calendar][history] · [Lives, Curve, Recipe.Issues][criteria]

## 2. Where `Intake` and `Stamp` come from

`ConnectedActivityE6.Intake` is a sufficient input package for the connected-activity service. `Application.intake_at` constructs it for each actual call satisfying `m < N`, `Lives B.bake N (m+1) p R` and `R.beta ∈ band B.a (m+1)`. Its fields are supplied as follows. [Exact theorem][intake]

| Intake field | Supplier in `Application.intake_at` |
|---|---|
| `ready : P.Funds S T` | `proceeds B N m p hm` on `T = ships B N m p` |
| `received : Presented.Fits T R x` | The same `Lives.path`, `Lives.clip`, `Lives.point`, and `B.bases` |
| `cap : R.Lawful ...` | `Lives.valid`; the path two-field bound is loosened by the proved calendar comparison; the regular and forced bounds are transported by exact clock equalities |
| `exponent` | `Lives.point` and the equality between the purchased stage profile and `B.a.params (m+1)` |
| `height` | `B.a.fits.delayed (m+1)` and `clock_next` |
| `sizes` | `Lives.point`, `coverSize` and `clock_next` |
| `window` | The incoming band hypothesis and `clock_next` |

The clock identity used in these transports is

\[
B.a.clock.\mathrm{hatBeta}(m+1)
=\mathrm{betaF}\!\left(G,B.a.clock.\mathrm{hatBeta}(m),
 (B.a.clock.op\,m\,p).patch.L\right).
\]

The statement called `SliceRows.Stamp T` is a separate stationary-geometry package. It contains two `Bed` witnesses; `Towers.Diagonal`, `Towers.Roll`; the signed-symmetry predicates `Sworn`; attachments to the same high and low paths; and two coercive `Floor` predicates. The exact producer is `PhysicalNext.Repeat.Opera.protocol`. It uses `B.plan.crossings`, `B.plan.stack`, the common `Sworn` supplier, `B.support.links`, and `B.plan.all`. `Stamp` is not obtained from `Intake` merely by renaming a bound. [Stamp and its cancellation theorem][stamp] · [Actual calendar producer][opera]

The source proves the quadratic cancellation before claiming the full nonlinear estimate. `SliceRows.linear_energy` is the equality between the stationary fine action plus the block-noise action and the coarse quadratic action. `SliceRows.accords` then obtains equality of the full linear cost and guide. The proof retains the same stationary map, the actual high/low metrics and their coercive bounds.

## 3. The reset service and its actual physical suppliers

`CouplingReset.correct` is a scalar service. `CouplingReset.advance` also needs `Remainder`. Neither theorem alone constructs its hypotheses. [Definitions and scalar service][reset]

For the source's input curve `Q`, its actual pushed density is

\[
\mathrm{target}\,Q\,x
=(B.a.clock.op\,m\,p).\mathrm{push}
 ((Qx).\mathrm{beta})\,((Qx).\mathrm{eval}).
\]

`Income` has four fields:

| Field | Exact obligation |
|---|---|
| `catalog` | Valid activity families with fixed labels and parameter continuity on the complete correction window |
| `pos` | Strict positivity of the actual pushed density at both calibration configurations, for every parameter in the input interval |
| `surplus` | The actual logarithmic two-configuration contrast differs from the predictor and background reading by at most `sites * funds` |
| `slow` | The change of the activity reading between any two correction values is bounded by `sites * funds * abs(b-a)` |

`Remainder` has three further fields: `shape` bounds the normalized shape error at every configuration by the scalar residual, so a residual root gives exact evaluator equality; `forced` gives the stronger forced-activity expenditure; `recipe` gives the actual `retain` and `next` predicates from the same output witness. The `shape` bound allows its constant to depend on the configuration and finite volume. Its role is exact identification at the root; it is not the uniform activity estimate needed for iteration. Those quantitative estimates are supplied separately by `records` and the stronger forced bound. [Exact ShapeControl and realizes][shape-control]

The physical-output route supplying these fields is explicit:

| Source declaration | What it produces from its stated inputs |
|---|---|
| `VerifiedReset.Return.earnings` | The actual push equals the intact Gaussian-sector integral, including the chart determinant, sieve, Haar products, block parameter and stationary displacement |
| `VerifiedReset.Return.grants` | That same integral equals `earlyValue` on every coarse configuration, and supplies `Prereset` |
| `VerifiedReset.Return.records` | Full output `Valid` and the stronger `KBound` at every correction value |
| `VerifiedReset.Return.catalog` | The fixed-label continuous catalog from `Local` and `Compared` |
| `VerifiedReset.Return.settled` | The canonical trial at the actual correction has evaluator `target Q x`, and its vacuum scalar agrees with the target's scalar |
| `VerifiedReset.Return.earns` | `Income` for that same ledger |
| `VerifiedReset.Return.physical_shape` | A normalized shape-error bound on every configuration, vanishing at a residual root |
| `VerifiedReset.Return.remainders` | All three `Remainder` fields, with recipe compatibility proved using the same `Batch` witness |
| `VerifiedReset.Use.Machine.packet` | Both `Income` and `Remainder` together |

[Intact integral and grants][inputs] · [Records, catalog, settled][payment] · [Shape and remainders][advance] · [Machine.packet][downstream]

The decisive equality is stronger than the bare assertion that a scalar root exists. In the source's notation, with `A = board B N (ledger B N m p X a)`, the proof of `Return.yield_shape` gives, for every `x ∈ l` and every real `d`,

\[
A.\mathrm{residual}(\mathrm{target}\,Q,V,
 \mathrm{predictor}\,B\,N\,Q,x,d)
=\left(d-\mathrm{Averaging.delta}(X.\mathrm{read}(a\,x))\right)
 A.\mathrm{leg}(V).
\]

The usable probe has `A.leg V > 0`. Consequently the residual root equals the correction already computed from the **whole** early activity, and `Return.settled` identifies the full evaluator there. `Return.remainders` reuses the exact same local-output witness to obtain its recipe obligations.

The full shape calculation is explicit in `VerifiedReset.Fixed.price_shape`. Its source variable `Δ` is the actual correction `Averaging.delta (X.read (a x))`. The output activities `terms` do not depend on their correction argument. For every coarse configuration `U`, this gives

\[
\begin{aligned}
A.\mathrm{shape}(\mathrm{predictor}\,B\,N\,Q,U,x,d)
&=\exp\!\left((\Delta-d)A.\mathrm{leg}(U)\right)
 A.\mathrm{shape}(\mathrm{predictor}\,B\,N\,Q,U,x,\Delta),\\
\frac{\mathrm{target}\,Q\,x\,U}{\mathrm{target}\,Q\,x\,1}
&=A.\mathrm{shape}(\mathrm{predictor}\,B\,N\,Q,U,x,\Delta).
\end{aligned}
\]

For `d ∈ window B.a m q`, the purchased reset price gives `|d| ≤ 1`. Therefore

\[
\left|e^{(\Delta-d)A.\mathrm{leg}(U)}-1\right|
\le
e^{(1+|\Delta|)|A.\mathrm{leg}(U)|}
|\Delta-d|\,|A.\mathrm{leg}(U)|.
\]

Combining this inequality with the exact residual identity gives the literal `ShapeControl` estimate

\[
\begin{aligned}
&\left|
A.\mathrm{shape}(\mathrm{predictor}\,B\,N\,Q,U,x,d)
-\frac{\mathrm{target}\,Q\,x\,U}{\mathrm{target}\,Q\,x\,1}
\right|\\
&\quad\le
\frac{
e^{(1+|\Delta|)|A.\mathrm{leg}(U)|}\,
|A.\mathrm{leg}(U)|\,
|A.\mathrm{shape}(\mathrm{predictor}\,B\,N\,Q,U,x,\Delta)|
}{A.\mathrm{leg}(V)}
\left|A.\mathrm{residual}(\mathrm{target}\,Q,V,
 \mathrm{predictor}\,B\,N\,Q,x,d)\right|.
\end{aligned}
\]

The coefficient is finite and nonnegative for each fixed configuration. No uniform bound on that coefficient is asserted. When the residual is zero the right-hand side is exactly zero; multiplication by the positive flat normalization gives the all-field evaluator equality. This calculation uses `settled`, the independently constructed physical output identity, and does not infer that identity from two probes alone. [Complete calculation][dial]

The output of `Machine.run` contains, for every `x` in the interval,

\[
\begin{aligned}
(\mathrm{result}\,x).\mathrm{eval}
 &=\mathrm{target}\,Q\,x,\\
\left|(\mathrm{result}\,x).\mathrm{beta}
   -\mathrm{predictor}\,B\,N\,Q\,x\right|
 &\le\mathrm{width}(B.a,m,q),\\
(B.a.\mathrm{budget}(m)).\mathrm{threshold}^{2}
 \left|(\mathrm{result}\,x).\mathrm{beta}
   -\mathrm{predictor}\,B\,N\,Q\,x\right|
 &\le\mathrm{forecastE}(B.a,m),\\
(\mathrm{result}\,x).v&=\mathrm{vac}(v\,x,\tau\,x).
\end{aligned}
\]

It also supplies the complete `B.Move`, not merely these displayed scalar consequences. [Machine.run and Return.reset][downstream]

## 4. How the same step becomes a full history

The `Use.Offering` obligation quantifies over **every** `N,p,m` with `m < N`, every nonempty closed parameter interval and every admitted continuous input curve. It produces one listing and one activity family on that interval, along with the atlas equality, local bounds and comparison continuity. `Use.supplier` combines that offering with actual startup curves to produce `CouplingReset.Supplier`. `CouplingReset.program` then gives `B.Program`. [Supplier quantifiers][stability] · [Offering and supplier][downstream]

The pure nonlinear construction supplies this interface through `Roost.Factor`:

| Step | Supplier |
|---|---|
| Startup curves | `Factor.originsHere`, from the actual menu and its start receipts |
| Output atlas, local bounds and parameter comparison | `Factor.offering`, using `Rain.glazing` and the same selected factor |
| Numerical clocks and reset costs | `Factor.machine` |
| Program | `Factor.worksNow` |
| Concrete output curve with retained accuracy | `Mallow.Spring.moves` |
| A complete surviving history with exact moves | `Graces.winnow` |

[Factor interface][factor] · [Spring construction and moves][spring] · [History selection][winnow]

`B.Move` contains exactly five fields: full evaluator equality, the recipe's next predicate, the output `Lives` package, the stronger forced bound, and the correction bound relative to the **same** `B.kin.alpha`. The source also distinguishes this correction bound from the physical running-coupling drift, which uses the separate kinetic estimate. The selected history retains the actual move witnesses and does not infer their existence from an abstract sequence of coupling numbers. [Move and Program][band]

The final submitted theorem uses the enhanced constructor
`selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric`, rather than stopping at an isolated `Factor`. Its producer chooses the raw supplier data before block lengths, then the required block-length lower bounds, then numerical delay conditions. It explicitly retains the original sheet and quote identities, the requests evaluated on the actual block lengths, and the common-period resources. The literal `Run` is made once by `engageWithCustodyFactor`. [Actual selector][selector] · [Resource-order producer][clock] · [Single Run constructor][run-constructor]

At the top level, `Independent.constructionRun` instantiates the remaining requests with actual suppliers, including `NativeComponentRecipe.available`, `floor`, `numeric`, `ActualRunNativeComponentRecipe.postnumeric`, and the concrete default resource dynamics. It then returns a funded run with its native component recipe attached. `fundedRun` chooses that run **before any extraction order or observable is specified**. These claims concern the quantifier order and visible proof terms; all estimates below the resource providers have not been independently rederived here. [ConstructionRun][construction-run] · [Native recipe][native-recipe] · [Binding to the actual Run][actual-native]

## 5. The fixed-volume ultraviolet limit is a Cauchy argument

`Campaign.Winter` records the convergence of the actual selected histories at a fixed period and fixed level in the completed weighted activity space. It retains the regular and forced support norms, their labels and hard-flag information. The vacuum scalar `v` is excluded from that finite-limit norm; `Jewel.costs` separately records its divergence to minus infinity. [Winter][winter] · [Jewel][finale]

The actual correlation limit proceeds through the following chain.

| Declaration | Exact role |
|---|---|
| `Bandage.Rising.latter` | Cauchy convergence after transport to one fixed intermediate level |
| `Bandage.Rising.arrives` | The original normalized correlation is Cauchy, using a uniform intermediate-level error estimate |
| `Campaign.sees` | Cauchy convergence at separated ancestral positions for the actual reference family |
| `Campaign.purchased` | Extend to the required positional Cauchy statement by density and equicontinuity |
| `FullVolume.positioned` | Produce smooth limiting kernels, normalized-coordinate derivative limits and smeared limits |
| `Campaign.realUV` | `PositionsUV R.family Extraction.Sequence.full` |
| `FullVolume.Final.from_spec` | Identify these full-sequence fixed-volume limits with the same table retained by the earlier extraction |

[Cauchy argument][timber] · [Actual family and full sequence][filled] · [Positional theorem][profiles] · [Identification with the same table][finale]

There is an explicit three-term estimate in `Rising.arrives`. Using its own local identifiers `p₀`, `V'`, and `t = ε/4`, it chooses an intermediate level `j` and a common cutoff threshold such that

\[
\begin{aligned}
\operatorname{dist}(p_0(i),V'(j,i))&\le t,\\
\operatorname{dist}(V'(j,i),V'(j,n))&<t,\\
\operatorname{dist}(V'(j,n),p_0(n))&\le t.
\end{aligned}
\]

The triangle inequality gives

\[
\operatorname{dist}(p_0(i),p_0(n))<3t
=\frac34\varepsilon<\varepsilon.
\]

The uniform comparison error is obtained from `Sever.echoes`; its intermediate-level denominator grows through `brisk(budget.B)`. The proof chooses the intermediate level **first**, and only then the sufficiently fine cutoffs for that fixed level. This estimate is the point at which small per-scale effects become a statement about actual full-sequence correlations.

`PositionsUV` quantifies over every fixed period `p`, finite word length `n`, fixed label list `v`, and every finite list of normalized-coordinate differences. It yields smooth limiting kernels on `NoHit`, local convergence there, and limits against the source's smooth compactly supported separated tests satisfying `suitable`. The cutoff threshold may depend on the period, labels, geometry and derivative list. It is not a uniform assertion for labels, derivative orders or tests that grow with `N`.

## 6. Lattice fields, the mixed limit, phases and reconstruction

The finite insertion is not an arbitrary function renamed as a field. `OctoberChain.actual_insertion_formula` unfolds it to its actual local section. `bareCoefficients` is the composition of the inverse terminal renormalization and the inverse threshold scaling. Both are linear equivalences at each fixed cutoff:

\[
C.O\,N\,p\,v\,x
=((C.S.a\,N:\mathbb C)^d)^{-1}
\,(C.\mathrm{localSection}\,d).\mathrm{places}
 (\mathrm{bareCoefficients}\,C\,d\,N\,p\,v)\,x.
\]

For each degree and each raw coefficient vector, `every_primary_is_represented` supplies a renormalized label, with the same label working at all lattice sites. This finite-cutoff bijection does not itself give a uniform bound on the inverse map or prove a nonzero continuum field. Those require the separate field-content and correlation theorems. [Actual insertion and representation theorem][chain]

For a fixed continuum field word `a` and a fixed separated test `t`, `every_field_word_has_lattice_origin` chooses raw label representatives `v` independently of `N,p` and proves the **ordered** pair of limits

\[
\begin{aligned}
\mathrm{smear}(N,p,v,t)&\longrightarrow\mathrm{row}(p)
 &&(N\longrightarrow\infty),\\
\mathrm{row}(o.\mathrm{per}(k))&\longrightarrow
 \int t(x)\,S.\mathrm{useAt}(S,x,a)\,dx
 &&(k\longrightarrow\infty).
\end{aligned}
\]

The first assertion holds for periods suitable for the test. The second uses the selected volume subsequence. Its target is the mixed table `S`. The theorem does not exchange these limits or identify each selected phase with a subsequential limit of the original periodic finite-volume states. [Exact lattice-origin statement][chain]

The phase certificate is tied to the actual commutative ground-state algebra. The phase-average identity returns the mixed table, and products of whole-word phase readings are fixed by products in that algebra. The reconstructed field products have vacuum expectations equal to the boundary distributions of the selected phase's continuation. `same_continuation_same_boundary` assumes equality of the analytic continuations; it is not an infrared-uniqueness theorem. [Phase and reconstruction consequences][chain]

`R2IGoals.fromFunded` selects one refined extraction, one table, one `Spec.Final`, and the corresponding all-character reconstruction and operator-product data. `Nonperturbative.continuum_with_position_tests` retains them together. `YangMills.constructed` exposes this same witness publicly, and `YMReview.Acceptance.combined_acceptance` adds the independent acceptance clauses to that witness. [Funded to continuum][accepted] · [Continuum assembly][continuum] · [Public construction][constructed] · [Combined acceptance][combined]

## 7. What this resolves, and what it does not

| Reading question | Answer established by the inspected source |
|---|---|
| Does the proof stop at `Income`/`Remainder` as new analytic assumptions? | The scalar service does. The full pure construction supplies them via `Machine.packet`, the actual nonlinear output and its common resource schedule. |
| Do two scalar probes determine the complete output? | The complete shape comes from `Return.physical_shape` and `settled`; the two-probe root agrees with the correction extracted from that same output. |
| Is a new coarse representation chosen independently at each level? | The program and history retain their actual labelled data, next predicates and moves. The full construction chooses one funded run. |
| Does one-loop asymptotic freedom alone establish the limit? | The source additionally needs the full activity bounds, exact push identities, parameter selection, normalized source transport and the explicit Cauchy argument. |
| Is the ultraviolet limit only subsequential? | `Sequence.full` is retained for the fixed-volume correlation limit. |
| Is the infinite-volume limit unique? | This endpoint retains a refined infrared subsequence; it does not assert uniqueness across such choices. |
| Is the selected phase the same object as the periodic mixed limit? | The source supplies a phase decomposition and reconstruction, with separate identifications. |
| Does the separate operator-product comparator necessarily use the same chosen witness as combined acceptance? | That separate endpoint has its own existential scope. Combined acceptance also retains its own source operator-product conclusions. These must be distinguished in a replay report. |

## 8. Exact reading frontier and next reproduction work

The registry's inspected declarations have source status only in this subtask. Their full transitive analytic suppliers have not all been read. In particular, the following remain independent reproduction work:

1. Expand the physical producer behind `Rain.glazing`, `Rain.topped`, `Rain.varnish`, `Planning.walls`, and the exact connected-activity bounds used by the output atlas. The visible consumer code supplies the named contracts, but reading its call is not a new proof of those bounds.
2. Reproduce the quantitative stationary-map, Gaussian, large-field and marked-source estimates used by `plentifulWithPrediction` and its descendants. Verify their constant dependence and the order in which lengths, delays and periods are chosen.
3. Expand `Sever.echoes`, `Bandage.Rising.cinema`, the coefficient-convergence and positive-normalization suppliers under the Cauchy argument. The triangle-inequality calculation above is complete; its analytic inputs still need their own derivations.
4. Continue through the infinite-volume compactness, reflection positivity, character decomposition, continuation and Wightman-domain proofs. The inspected endpoint retains these conclusions, but this note has not rederived all their analytic content.
5. Finish the unchanged-source submission build, all 43 review modules, the allowed-axiom audit, all Comparator controls and the three actual endpoints. Do not substitute this registry checker or the existence of an upstream log for that replay.

No change to the supersymmetric action, no supersymmetric output-closure theorem and no new construction score follows from this pure-source reading. The next mathematical unit should be one of the explicit producer estimates above, with a derivation and separately attributed review.

## Source and check record

`source_registry.json` pins the files, declaration tokens, line locations and SHA-256 values used here. Run from this directory:

```sh
python3 -I -B verify_source_registry.py \
  --source-root /path/to/YM/submissions/openai-20261028 \
  --archive-root /path/to/OpenAI-YM-20261028
```

The archive comparison applies to the original submission files; review files and worked examples are hashed separately. The checker rejects declaration prefixes and commented-out declarations and requires an exact declaration token at the recorded line. This is a source audit, not a Lean build or a proof-term dependency audit.

[lattice-example]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/docs/examples/LatticeAndScale-20261028.lean
[history]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean
[activities]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Activities.lean
[masks]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Masks.lean
[criteria]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shoot/Criteria.lean
[intake]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Intake.lean
[stamp]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Voyage.lean
[opera]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Opera.lean
[reset]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Advance.lean
[shape-control]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Reset.lean
[dial]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticBridge/VERIFIED_RESET_STEP/Dial.lean
[inputs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticBridge/VERIFIED_RESET_STEP/Inputs.lean
[payment]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticBridge/VERIFIED_RESET_STEP/Payment.lean
[advance]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticBridge/VERIFIED_RESET_STEP/Advance.lean
[downstream]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticBridge/VERIFIED_RESET_STEP/Downstream.lean
[stability]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Stability.lean
[factor]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Roost/Foundry.lean
[spring]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Mallow/Pediment.lean
[winnow]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Graces/Eagles.lean
[band]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PCalc/Band.lean
[selector]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/NativePreselectedPostnumericPeriodRun.lean
[clock]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/NativePreselectedPostnumericPeriodClock.lean
[run-constructor]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/RG05Preconstruction/PeriodConstruction.lean
[construction-run]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Independent/ConstructionRun.lean
[native-recipe]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/NativeComponentRecipe.lean
[actual-native]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integration/ActualRunNativeComponentRecipe.lean
[winter]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Glide/Vac.lean
[finale]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Finale/Program.lean
[timber]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Timber.lean
[filled]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Fields/Filled.lean
[profiles]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/FullVolume/Profiles.lean
[chain]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/docs/examples/OctoberChain.lean
[accepted]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/R2I/Campaign/Accepted.lean
[continuum]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Nonperturbative/Continuum.lean
[constructed]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/Construction.lean
[combined]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/CombinedAcceptance.lean
