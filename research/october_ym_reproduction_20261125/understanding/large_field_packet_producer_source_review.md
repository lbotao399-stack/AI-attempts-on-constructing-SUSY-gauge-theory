# Independent source review of the actual large-field packet producer

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `ym_proof_understanding`.
Reviewed author: ChatGPT, GPT-6 Astra Pro, `identify_october_source`.
Date: 25 November 2026. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

**Result:** the shared-warning estimate, actual covariance, full packet
normalization, complete optional alphabet, common grant, and fixed-sector
integral agree with the inspected source bodies. No substantive correction
was required. This acceptance is a bounded mathematical/source review.
It is not a Lean run or a verification of all transitive energy and geometric
estimates.

## Accepted snapshot

| Artifact | SHA256 |
|---|---|
| `large_field_packet_producer_derivation.md` | `1199c4157b25dd41c31b2673ad43af3675f76191e672e3adb36051f92603f3ce` |
| `large_field_source_registry.json` | `dd1a46f20ed3bf6e42fe76155bee084edb66afa2a51771da44136aea76fd883f` |
| `large_field_independent_registry_check.json` | `0d8d2970bb54aa635be20f29da29dd1ee56ff226c6bd513bedcc1aa754d5f78c` |
| `verify_source_registry.py` | `c9b35cb1cdec4600d3ab1d8c1c91d57646f38b440f4587fe4cb0dbd4d7dc5345` |

The primary text is the committee package at
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission/`. All 71 registered files also match
the original archive recorded at
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
These are expected source pins; the lexical checker does not authenticate
Git history.

## Independently inspected proof bodies

Paths below are relative to `submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/`
unless stated otherwise.

| Passage | Bodies and definitions checked | Result |
|---|---|---|
| Correlated Gaussian tail | `Many.lean`: `sweep`, `shading`, `sound`, `audible`, `orthant`, `rectangle` | The full covariance matrix remains in the moment-generating function. The source first bounds each signed orthant, then pays exactly `2^X.card` sign assignments. No independence of coordinates is assumed. |
| Shared warning witnesses | `Crash.lean`: `Crash`, `sounded`, `count_for`, `shattered` | The chosen coordinate image has cardinality at most the warning set's cardinality; each coordinate can witness at most `ballCost D * m` warnings. The image need not have the same cardinality as the warning set. The exponent pays this multiplicity before the bound is converted back to the full warning count. |
| Actual covariance | `Shutter.lean`: `shutter`, `kernelA`, `driftM`, `μ`, `relating`, `Rotator`, `shoots`; `PressureC.lean`: `frameMean`, `Allow.mate`, `Allow.drift`, `ground_C`; `Resolvent.lean`: `Allow` and its displayed constant definitions | `relating` is the symmetrized finite-window inverse, not a diagonal covariance substituted into the estimate. `Rotator.fullC` supplies positive definiteness. `Allow.mate` and `Control.top` supply the actual quadratic upper bound used by `alarm_bills`. The underlying Green inverse/Schur estimates are imported. |
| Physical threshold | `ResponsePrice.lean`: `catastrophe`, `dice`, `shocks`, `warning_count`, `staffed`, `charge_area`, `alarm_bills` | The threshold uses the same `R.beta` as the representation. The factor `ξ/4`, both census constants, and the complete Gaussian price are retained. The rate may be any prescribed real number, with the tail chosen before all actual coats and finite warning sets. |
| Warning implication | `Peak.lean`: `gStep`, `atmos`, `liftA`, `watch`, `watch_bonds`, `scopes`, `ready`; `Alert.lean`: `rawStorm`, `mayor`, `aura`, `detect`, `fires_at`; `Guards.lean`: `watch_turn`, `mandatory_far`, `blowing` | Every physical warning channel is retained. `ready` supplies the fine and predictor plateaux at the same input, with the full mean and Gaussian field. `blowing` covers all five panic channels; the separate aura case uses the full bond guard. The contrapositive then supplies the simultaneous catastrophe event. |
| The same physical energy grant | `Sector.lean`: `Wide`, `rotate`, `bought`; `AssignedPrice.lean`: `expenses`, `earns`; `Annulus.lean`: `turn_debit`, `fosters`, `light_costs`, `annulus` | `Wide.bought` applies the same `PointCharge` to the rotated actual tree/store and then averages. The assigned annulus bound retains the actual input, predictor, kept paths and full store. Its four nonlinear prices are named separately and remain imported at their analytic interiors. |
| Complete packet normalization | `Steam.lean`: `measure_g`, `far_bills`, `pens`, `steamLog`, `steam`, `steam_le`, `aftermath`, `scaled`; `Revenue.lean`: `Pack`, `ticket_cost`, `sweeps`, `upkeep`, `steam_prices` | The chart scale, `sqrt (2*pi)`, actual `gStep beta`, all ticket/profile/guard factors and the full free-bond normalization are retained. The final price is obtained with `C = 1 + K` after the same physical grant pays the packet. The proof covers the zero branches explicitly. |
| Full inherited exponent | `Inherited.lean`: `expo`, `stone`, `stone_full`, `income`, `full_sieve`, `space`, `extra`; `Receiving.lean`: `inherit_bills`, `space_ne`, `mayer_abs` | All six addressed channels remain distinct: regular activity, cubic, quartic, loop, fine tail and coarse tail. The coarse tail has the positive extraction sign. True lengths and old covers remain in the invoices. The finite six-price sum is absorbed only after choosing a strictly smaller rate exponent. |
| Full logarithmic alphabet | `Depot.lean`: `LogIndex`, `inhale`, `bag`, `fuel`, `farLog`, `raiseAir`, `exChart`, `Port`, `dynasty`, `minorizes`; `Quotation.lean`: `Stamped`, `Offer`, `recommends`; `Narrow.lean`: `minute` | The five chain channels, scalar pieces, raw exponent and actual forced activities are all present. The raw, determinant and scalar prices are combined before the Mayer factor is bounded. The guard and the field entering these factors remain the actual coat's. |
| Full optional purchase | `Weights.lean`: `Sales`, `atom`, `together`, `price_fst`; `OptionCost.lean`: `Alphabet`, `lengths`, `ratesCombine`, `exponent_fee`, `costs`, `pay_for`; `Push/ABSOLUTE_SUMS/Buy.lean`: `quote`, `quoted` | The warning price includes its amplitude, support census, spatial exponential and simultaneous probability. Forced and logarithmic extra lengths remain in their actual addresses. The numerical purchase uses the same positive grant as the physical packet and reserves its stated half-grant. |
| Actual assembly | `Issue.lean`: `Order`, `GrantBodies`, `Invoices`, `issue` | The source fixes the pre-`L` integer, then `L,W,μ`, then the patch and quantitative order, then the common cutoff tail. Every later forest, coat, actual intake and finite word is quantified after that tail. No new grant is chosen for optional factors. |
| Full sector integral | `Batch.lean`: `Head`, `blaze`, `vertex`, `body`, `vertex_b`, `body_b`, `Cash`, `circulates`; `Weaving.lean`: `combined`, `voice`, `every`, `lease`, `integrated`, `statements` | The body is the complete finite product at one common frozen Haar field and one common Gaussian field. `circulates` transports the same witness. The indicator of one joint catastrophe event bounds the whole product. Integrating the Haar variable contributes exactly one. |

## Exact quantitative checks

The following symbols are the local bindings already used in `alarm_bills`:
`p(x) = Delay.fineMonitor G L x`,
`H(x) = p(x)^(1/2)`,
`ε = ξ/4`,
`V(x) = ballCost (2 * radiusB x)`,
`W = warning_count L`,
`M = payE η r Q (tubularPrice G L)`.
The common tail gives \(V(x)W\leq H(x)\), \(|M|/\varepsilon\leq p(x)\),
and \(H(x)^2=p(x)\). Consequently
\[
\begin{aligned}
M/2+\varepsilon H(x)V(x)W
&\leq\varepsilon p(x)+\varepsilon H(x)^2\\
&=2\varepsilon p(x)
=\frac{\xi}{2}p(x)\\
&\leq\xi X.t\bigl(\operatorname{gStep}(R.\beta)\bigr)^{-1}.
\end{aligned}
\]
This is precisely the `shattered` hypothesis, with its parameter `H` set to
`ε * H(x)`. The resulting actual price is
\[
\left[
2\operatorname{ballCost}(2\operatorname{radiusB}(x))
\operatorname{tubularPrice}(G,L)
\exp\!\left(
-\frac{\xi}{4}\operatorname{Delay.fineMonitor}(G,L,x)^{1/2}
\right)
\right]^{v.\mathrm{card}}.
\]
The shared-witness cardinality is used before this power is formed. It is
not inferred from independent warning events.

For the actual packet normalization, `measure_g` is the source's positive
quantity
\[
\operatorname{measure\_g}(\widetilde N,\beta)
=\widetilde N.\mathrm{scale}
\left(\sqrt{2\pi}\,(\sqrt{\beta})^{-1}\right)^{|G.\mathrm{ColorIndex}|}.
\]
At \(\beta>0\), its logarithm retains the term
\(-|G.\mathrm{ColorIndex}|\log(\beta)/2\), together with
\(\log(\widetilde N.\mathrm{scale})\) and
\(|G.\mathrm{ColorIndex}|\log(\sqrt{2\pi})\).
`Steam.scaled` bounds this complete logarithm. The subsequent counts pay
the exact source radii `200*B`, `304*B` and `10*B` before the common
`bill^5` bound is applied. Only the proved nonnegative far energy is
discarded in the upper bound.

In `Buy.quoted` the source's local
\(M=\operatorname{hatWin}(G,L,\mu/2,1/2,x)\) satisfies
\[
M=\frac{\mu}{4}\operatorname{Delay.fineMonitor}(G,L,x)^2,
\qquad
2M\leq\beta\mu\operatorname{fiery}(G,x,L)^2.
\]
Each of its two root-hit contributions is at most
\(R.\delta/(16\operatorname{ballCost}(B))\), so the purchase is exactly
\[
\frac{4\operatorname{ballCost}(B)}{R.\delta}
\left(
e^{-M/4}+\operatorname{betaF}(G,x,L)^{R.\mathrm{rate}}
\right)
\leq\frac12.
\]
This arithmetic uses the same \(\mu\) as `steam_prices`.

Finally, use exactly the symbols of the note's section 10 and its source
`H : Cash W x μ L R o C T I`. Then `Cash.statements` bounds the actual
complete body:
\[
\begin{aligned}
&\int
\left\|X.\mathrm{body}
(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))\right\|
\,d\bigl((F.\mathrm{order}(G)).\mathrm{prod}\,X.\mathrm{dice}\bigr)(Y,z)\\
&\leq
X.\mathrm{dice.real}
\bigl(X.\mathrm{catastrophe}(o.\xi,I.\beta,\operatorname{blaze}(p))\bigr)
\prod_{i\in p}H.\mathrm{fair}(i)\\
&\leq H.\mathrm{alarms}^{(\operatorname{blaze}(p)).\mathrm{card}}
\prod_{i\in p}H.\mathrm{fair}(i)
=\prod_{i\in p}H.\mathrm{text}(i).
\end{aligned}
\]
The frozen field replacement leaves the
covariance and catastrophe event unchanged; the mean and actual factors
continue to use that frozen field. The held choice and forced-selection
data are not replaced by an independent average inside this inequality.

## Scope and remaining analytic work

The energy assembly was also checked at its actual interface:
`Next/FLUCTUATIONS/Grants.lean` supplies `grants` through
`Integrated.pressure_grants bare`; `Bid/Energy.lean`'s `issues` explicitly
consumes `E01` through `E09` and `EBare`. The early energy calculations
in sections 1–3 are not the focus of this independent review. Their full
`Work.E09` and `bare` derivations are the author's inspected calculations;
this review does not claim a second independent audit of all those bodies.

In particular, **Work E01–E08 remain imported analytic/geometric producers**.
The review does not promote their existence in the call chain into an
independent derivation. The Green weighted inverse/Schur estimates,
upstream row/frame coercivity, nonlinear annulus prices, chart and
condensation estimates, raw atom/path-series bounds and itinerary
suppliers likewise retain the frontier stated in section 11.

The joint finite-warning bound applies to finite sets of distinct warning
addresses, including the empty set, overlapping supports and shared
Gaussian witnesses. It supplies no independent factor for repeating one
warning address in a later Mayer logarithm. The exact blocking identity,
connected summation and repeated-polymer logarithm remain separate work.

The independent checker passed **71 files, 465 declaration tokens,
71 original-archive comparisons and 115 referential supplier edges**.
The author's inspection classifications are 223 definitions/contracts,
209 statements/proof bodies and 33 unexpanded imported contracts.
Those counts describe that registry, not the number of proof bodies
independently read by this reviewer. The checker performed no Lean
elaboration, kernel verification, namespace resolution or semantic edge
verification; `lean_run` and `proof_verified` are `false`.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112

