# Independent review of the E01/E03/E04 analytic producers

**Accepted within the stated source-derivation scope. No mathematical or
editorial change was needed. This review does not claim Lean verification
or a complete transitive proof of the October theorem.**

Task `october-pure-reproduction`, Issue #112.
Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/ym_proof_understanding`.
Author of the reviewed unit: `/root/identify_october_source`.

## Frozen objects

| Object | SHA-256 |
|---|---|
| `understanding/gauge_analytic_producers_derivation.md` | `4b19218a4a9a949b8b92b59f98c077904a861f7daff387e2b752d101ed677189` |
| `understanding/gauge_analytic_producers_source_registry.json` | `3e8c8b9df22b135de8989cba2f6493cd9759a696e0f8cd8c0c6bd8370362e749` |
| `understanding/gauge_analytic_producers_registry_check.json` | `f09f7c6fb19a59d5873ec9b304ece9820ee6f2e77ae45b5f05812aefc0869958` |
| `review/gauge_analytic_producers_registry_independent_check.json` | `f09f7c6fb19a59d5873ec9b304ece9820ee6f2e77ae45b5f05812aefc0869958` |

The independent receipt is byte-identical to the author's receipt.
It passes **40 whole files, 358 exact declarations, 40 original-archive
comparisons and 144 registered reference checks**. The inspection
annotations comprise 207 definitions/contracts, 150 inspected proof
bodies, and one explicit imported contract. These are author inspection
annotations; the checker does not validate that inspection or prove
the statements.

The committee pin is
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
The compared original archive is
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
The checker does not authenticate Git history or resolve Lean namespaces.

## Independent mathematical checks

### 1. One actual field family and the exact quantifier order

I read the literal `Teller.Funds/live/Serves`, `Plot` and
`E01/E03/E04` contracts. The note correctly places the eventual scale
threshold before the live periods, tube, forest, stores, fields and
tag array. The conditions retain the same
`S,T,F,A,U,k,V`, the actual slice and every `Plot` clause.

The output constants precede `L,W`. E01 requires `W>0`;
E03 and E04 do not add that hypothesis. The actual E03 producer is
valid at every real scale, conditional on the supplied `Funds`.
E04 may inherit an eventual tail from an arbitrary supplied E03.
No positivity premise on the bare number `P.C` is introduced.

### 2. E01 cover multiplicities and the exact finite count

I read every proof in [Work/E01.lean][e01], including
`port_charge/mcharge_le_one/mcharge_maps/mcharge_count`,
`place_card/dome_card/flag_count` and `witnessed/answer`.
The exact cover-to-torus regrouping retains `mcharge`.
The inequality `mcharge≤1` is used only after
\[
2\operatorname{macroR}(S.\operatorname{patch})<f.\operatorname{val}.
\]
The live coarse-period condition and the actual eventual radius
tail supply this premise in `answer`.

The geometric and type-count calculations agree:
\[
\begin{aligned}
\operatorname{macroR}(S.\operatorname{patch})
 &=(S.\operatorname{patch}.J+7)S.\operatorname{patch}.L.\operatorname{val},\\
\operatorname{volumePrice}(R)&=24(2R+1)^4,\\
\operatorname{volumePrice}(2)&=15000,\\
N
 &=24(2(P.j+8)+1)^4+15000+(P.j+8)
      +(2(P.j+8)+1)^4\\
 &=25(2P.j+17)^4+P.j+15008.
\end{aligned}
\]
The four touched-site bound, six plaquette types, and transpose
macro count are all retained. The note correctly uses the halo
image-cardinality inequality even when the halo wraps.

The threshold comparison uses the exact exponent
\[
\frac1{200}-\frac12+\frac1{200}=-\frac{49}{100}.
\]
The contradiction in `witnessed` uses the actual four terms of
`fuel` and the actual spent costs/aisles. It does not replace the
tagged predictor by another field. Both strict thresholds in
`tides` and `spend` are preserved. All five `Payments` and all
three `MacroStore` outputs are stated at their correct domains.

### 3. E03 physical kernels, summability and both directions

I read every proof in [Work/E03.lean][e03], including
`anchored_of_terms`, the full endpoint argument,
`lane_anchored/leap_anchored` and `answer`. I also checked the
literal `priced/casted/lane/leap` definitions, `Towers.Deep`,
`splitCo`, and the `Width.unweighted` passage.

The full adjoint transport is bounded in operator norm before the
cover sum. Each cover displacement keeps its own term even when
several displacements wrap to the same endpoint. The unique finite
destination/source-site identity is used only after absolute
summability is supplied.

For the lifted kernel, the exact type count and physical bounds are
\[
\begin{aligned}
\#\operatorname{Layers2}&=12,\\
\#\operatorname{Co}(L,\operatorname{Layers2})
 &=12(L.\operatorname{val})^4,\\
\text{row bound}
 &=\frac{12P.C}{(L.\operatorname{val})^2},\\
\text{column bound}
 &=12(L.\operatorname{val})^4
       \frac{P.C}{(L.\operatorname{val})^2}
   =12P.C(L.\operatorname{val})^2.
\end{aligned}
\]
The other complete column type factors are `4` and `16`.
The exact common witness
\[
\max\{1,\max\{12P.C,\max\{4P.C,16P.C\}\}\}
\]
and the `Allowance` row/column scale powers agree with the source.
The anchored conclusion is correctly restricted to endpoint
incidence of the actual kernels; it is not promoted to a
whole-operation locality theorem.

### 4. E04 every row label, global selector and exact room

I read every proof in [Work/E04.lean][e04], including the complete
summability/rearrangement arguments and both branches of
`thinned_le`. The source `grain` sum retains all natural labels;
coincident torus landings do not identify labels.

The full row cost is `a.paths` and the full transpose cost is
`6*a.paths`. The source `Stage.slow_selector` inequality,
\[
12\leq a.\operatorname{clip}.\operatorname{relaxation}
                 \,a.\operatorname{width},
\]
supplies the needed exponential comparison for every actual Slot.
The physical estimate bounds the entire `G.Color` vector.

The selector remains quantified over every torus face. The seventh
`LaneCounts` clause locates every violating witness by
`G.chord_le_two` and `eventually_room`. It does not replace that
selector by a local predicate.

I separately recalculated the displayed integer margins. With the
source hypothesis `log x≥100r+100` and `r>0`,
\[
(\log x)^2-50r\log x-50
\geq5000r+9950>0.
\]
Together with `k<r log x` this supplies the asserted natural
division bound, including the extra unit. The first room clause
retains the exact denominators `100000` and `50`.
The parameter of `eventually_room` may be any fixed real shift;
the separate threshold-ratio lemma requires its nonnegative shift.
These scopes are correctly distinguished.

### 5. The three maxima and their common pre-blocking price

The source capacity is exactly
\[
\operatorname{capacity}(a)
=7a.\operatorname{paths}
   +\sqrt{a.\operatorname{clip}.\operatorname{direct}}.
\]
The direct-curvature and retained path branches are both covered.
The zero-toll branch uses the full curvature-norm bound to force
that whole vector to zero.

I checked the complete finite operator action in `zip_le` and
the precise `max_paid` substitutions. The bounds on `vision`,
`Mv` and `Mw` preserve their different full carrier domains.
The lifted row retains `L.val⁻²`; no column factor is substituted.
The common price is exactly `2*A*(1+C)` with
`A=capacity P.top+capacity P.below` and the supplied E03 price `C`.
Both lanes retain their original cut units `1` and `L.val`.

### 6. Actual physical consumers

I read the complete [Bare][bare] proof, the complete
`E06.dropped_cost/dropped_bill/answer` bodies, the complete
[E07][e07] body, `E09.assemble/answer`, and the literal
`Integrated.pressure_grants` call.

| Consumer | Independently checked use |
|---|---|
| `Bare.lower_cost/bare` | The two full Bool branches and the literal quadratic `1/2` yield the exact `loss`; E01 is called at `δ=1` and `Maximum.up` bounds the same full vision field. |
| `E06.dropped_cost` | An actual failed-selector witness is placed in the paid region by `LaneCounts.dropped`. |
| `E06.dropped_bill` | `attic/finite/back/maps/valued` retain the complete transpose budget and all labels when summing over the actual swell. |
| `E06.answer` | Both fine payments use `Maximum.phi` and the noise payment uses `Maximum.hot`, with block floor before `W` and scale tail. |
| `E07.price_at/answer` | The small-field transferred cost retains the positive `L²` column factor; fine excess uses the fiery threshold and noise excess uses every aisle. `Payments.covers` supplies the final `Z*N+1` enlargement. |
| `E09.assemble/answer` | Exact flags, outside-face and spent-input counts are used on the same live data and eventual tail. |
| `Integrated.pressure_grants` | The actual E01–E09 chain is supplied to `Bid.issues` with its separate `EBare` input. |

## Bounded acceptance

The note closes the **direct** E01/E03/E04 producers conditional on
their literal `Funds` and group contracts. The native full-field
operators and all source label families remain unchanged.

This review does not reproduce the producers of
`Funds.feeds` or `Funds.crosses`, the nonlinear analytic premises
behind `Pressure.planting/qdc`, or every E05–E09/`EBare` estimate.
The gauge curvature and adjoint identities are used as their whole
source contracts. Reading selected energy consumer bodies verifies
their use of these receipts; it does not close their other
transitive suppliers.

No Lean command was run. The independent lexical result establishes
file identity and exact declaration/reference consistency, separately
from the mathematical source-body review above.

[e01]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E01.lean
[e03]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E03.lean
[e04]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E04.lean
[bare]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FLUCTUATIONS/Bare.lean
[e07]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E07.lean
