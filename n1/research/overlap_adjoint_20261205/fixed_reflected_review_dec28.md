# Review of the fixed reflected integral for the spatial pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for [fixed_pair_iff](FieldMatch/FixedPair.lean) 33–66,
`fixed_reflected`, `fixed_error` and their conditional use in
[gap_of_trace_fields](FieldMatch/TraceGap.lean). I reviewed the ten
Fixed modules, both Heat revisions and the three Trace changes.
The equivalence concerns the existence of polynomial weights. The
exponents can change. The fixed integral is an extension of the
selection argument in Kai Xu, *The Chiral Ring and the Mass Gap in
Four-Dimensional Super Yang–Mills Theory*, v2, Appendix D.6, lines
2071–2103.

| Item | Git identifier |
|---|---|
| Main input | 74eb66aef00acc6d6de69b66025f6e90a017c3c5 |
| Reviewed commit | 29032b6194f7f3b628e9963f8f1942fef83a4d17 |
| Root tree | fbd0b4086a44204d7fa2f2f0b046b0ce2e773219 |
| FieldMatch tree | 8e2eb462a6dce60a8542e398e129f2259d4616ad |
| FixedPair.lean | 2ae728502561a1430558acc72d3f887467aa3669 |
| FixedBand.lean | 787827d71baceaf4d5a3a7c4c92aa408dc52ffec |
| FixedVacuum.lean | 6840e973d8cd41b7d4bf67c0f25a4536274f4559 |
| HeatPeak.lean | 522508c088f8ba4765ba6e7e531bf66b5d96abaf |
| HeatLift.lean | 1abd0bf344686fbf6e77cfad5f2babd603278ee1 |
| TraceGap.lean | 0ba198d5653244d4986b09aae2b64cbf472daa6d |

## Scalar integral to uniform vacuum convergence

For separation $r=e^{-t}$, $X$ is the restored sum of the two ordered
products $a_{n,+}S_-+S_+a_{n,-}$ of current component $a_n$ and scalar
$S$ at the sites $\pm rw/2$ along spatial unit direction $w$. Here $n$
labels the null direction in the current. The
subtraction $Y$ is the embedded `polar_series` at the same direction.
[HeatInward](FieldMatch/HeatInward.lean) 49–82 and
[HeatPair](FieldMatch/HeatPair.lean) 36–45 give the compatible blocks
$R(t,K)$ of $X-Y$ at energy $K$. For Hamiltonian $H$ and ground
vector $\Omega$, [FixedVacuum](FieldMatch/FixedVacuum.lean) 32–36
uses $n$ for an independent nonnegative integer weight. It requires,
eventually in $t$, the finite
limit at **every** $0<s\le1$ and integrability of its weighted value,
$$
 G(t,s)=\lim_{K\to\infty}\|e^{-sH}R(t,K)\Omega\|^2,\qquad
 \int_{(0,1]} s^nG(t,s)\,ds\longrightarrow0.
$$
For $0<d\le K$, the energy projection $P_d$ takes the vector at $K$
to the vector at $d$. Thus the squared norms increase with $K$.
[FixedIntegral](FieldMatch/FixedIntegral.lean) 29–69 uses
$1/(2K)<s\le1/K$ and $K\ge1$. The inverse heat cost is at most $e$.
The interval has length $1/(2K)$, so
$$
 \|R(t,K)\Omega\|^2
 \le e^2(2K)^{n+1}\int_{(0,1]}s^nG(t,s)\,ds.
$$
Consequently for each $\varepsilon>0$, eventually in $t$,
$\|R(t,K)\Omega\|\le\varepsilon K^{n+1}$ simultaneously for **all**
$K\ge1$. This is `fixedVacuum` with exponent $n+1$. Pointwise
convergence in $t$ separately on each band would not justify the
next step.

## Moving bands and local approximation

Assume `fixedVacuum` with exponent $k$. With the background bound
$\|X(t,K)\|\le C r^{-N}K^m$, $N\ge0$,
[FixedPrice](FieldMatch/FixedPrice.lean) 26–56 uses tolerance one
to obtain at each fixed $K\ge1$
$$
 \|r^{N+1}Y(t,K)\Omega\|
 \le CrK^m\|\Omega\|+r^{N+1}K^k\longrightarrow0.
$$
The [fixed-field separation and finite span argument](short_reflected_review_dec28.md)
then gives a bound $\|R(t,K)\|\le B r^{-N}K^m$ with possibly enlarged
constants and exponents. This uses the image of the polar rows modulo
all relations among their blocks. It requires no bound on redundant
coefficients.

Choose an integer $b$ with $b-m>4(N+1)$ and $b\ge k$.
If `fixedBand` fails, some $\varepsilon>0$ gives arbitrarily large $t$
with $\|R(t,K)\|>\varepsilon K^b$ for some $K\ge1$.
[HeatPeak](FieldMatch/HeatPeak.lean) 59–94 chooses $T$ such that
$\|R(t,T)\|/T^b$ exceeds half the supremum of $\|R(t,K)\|/K^b$. For sufficiently large $t$,
$$
 Br^{-N}\le r(r^{-1/4})^{b-m},\qquad r\le\varepsilon/2.
$$
Hence $T>r^{-1/4}$ would contradict the strict lower bound below.
For all $x\ge1$ the selection satisfies
$$
 1\le T\le r^{-1/4},\qquad
 \|R(t,T)\|>(\varepsilon/2)T^b,\qquad
 \|R(t,xT)\|\le2x^b\|R(t,T)\|.
$$
[FixedBand](FieldMatch/FixedBand.lean) 25–66 takes a sequence of such
$t$ tending to infinity. For each fixed integer $j\ge0$ and $\eta>0$,
use the vacuum tolerance $\eta\varepsilon/(2(1+j)^k)$. Eventually
$$
 \frac{\|R(t,(1+j)T)\Omega\|}{\|R(t,T)\|}
 <\eta\,T^{k-b}\le\eta.
$$
The normalized blocks are the **adjoints** divided by $\|R(t,T)\|$.
Their adjoint vacuum vectors therefore obey this estimate. The
zeroth block has norm one. No rate in $r$ entered the vacuum bound.

[HeatLift](FieldMatch/HeatLift.lean) 22–70 uses
[short_column](../mass_gap_formal_20261227/XuGap/LiftShort.lean) 15–23.
The [summable bound](../mass_gap_formal_20261227/XuGap/LiftVacuum.lean)
43–65 at fixed smear decays as $(1+j)^{-2}$, uniformly along the
sequence. The uniform column cost is fixed before the
short support radius $\rho$ and approximation tolerance are chosen.
For $0<2\rho\le1$, eventually $rT\le r^{3/4}\le\rho$, giving
$$
 r/2+\rho/T\le3\rho/(2T)<7\rho/(4T)<2\rho/T .
$$
[HeatField](FieldMatch/HeatField.lean) 60–88 supplies simultaneous
local approximation with measurement scale $T(2\rho/T)=2\rho$.
[D5.uniform_separation](../mass_gap_formal_20261227/LocalBounds/Bounded.lean)
755–791 forces the compressed column to vanish in the limit, whereas
[LiftCuts.recover](../mass_gap_formal_20261227/XuGap/LiftRecover.lean)
54–69 bounds its norm below by $1/2$. This contradiction proves
`fixedBand`.

## Weighted operator and converse

[FixedControl](FieldMatch/FixedControl.lean) 19–60 derives convergence
to zero on each $d>0$ by compression at $\max(1,d)$.
For $l=b+1$, dyadic reconstruction gives a norm limit $Z(t)$ with
$$
 P_d Z(t)P_d=(1+H)^{-l}R(t,d)(1+H)^{-l},\qquad
 \|Z(t)\|\le(1+4\cdot2^b)\varepsilon
$$
eventually for each $\varepsilon>0$. The cut identity then holds for
every $d>0$. These conclusions together with `fixedBand` constitute
`fixedControl`.

Conversely [FixedWeight](FieldMatch/FixedWeight.lean) 19–62 uses
$e^{-sE}(1+E)^l\le e\,l!/s^l$ for $E\ge0$ and $0<s\le1$.
The right weight fixes the ground vector. Thus
[FixedUpper](FieldMatch/FixedUpper.lean) 20–63 gives
$$
 s^{2l}\|e^{-sH}R(t,K)\Omega\|^2
 \le(e\,l!\,\|Z(t)\|\,\|\Omega\|)^2.
$$
[FixedMonotone](FieldMatch/FixedMonotone.lean) 20–68 obtains the
cutoff limit by monotonicity and this common bound. The heat semigroup
makes each reading decreasing in $s$, giving measurability.
[FixedScalar](FieldMatch/FixedScalar.lean) 20–51 integrates the
dominated limit at weight $2l$. This proves the exact scalar criterion
without interchanging the separation and cutoff limits.

## Scope and evidence

[TraceExpansion](FieldMatch/TraceExpansion.lean) 88–102 and 132–140
allows the disk trace or the reflected test. The latter accepts either
the earlier rate test or this integral. [TraceProbe](FieldMatch/TraceProbe.lean)
85–92 obtains `spatial_error` by fixed-band norm convergence.
The theorem gives no converse from [spatial_error](FieldMatch/PolarPart.lean)
48–57 alone. [TraceGap](FieldMatch/TraceGap.lean) 84–131 retains
one system for both finite requests and one threshold for the sector.

The actual vanishing integral has yet to be supplied. Equality with
independent lattice correlators is also open. The graded field
matching, cyclicity, sixteen [graph projection relations](../mass_gap_formal_20261227/LocalBounds/Continuum.lean),
angular data and radial identifications in the [trace review](trace_review_dec28.md)
remain prerequisites. No additional H1 or U1 atom closes. The diagnostic
verifier returned H1 74 and U1 51 with both terminal flags false.
I changed no scores.

I checked 1,456 frozen source modules and reconstructed two aggregate
imports using the [spatial review](spatial_fields_review_dec28.md) pins.
All 191 matching modules lie in the `TraceGap` import closure.
I checked all 584 prior `shortreplay1` reports. Of these, 576 concern
176 unchanged sources. Among those, 33 modules with 115 reports
transitively import the revised Heat modules. Their earlier logs
establish prior-source evidence only. The 15 changed direct sources
match the commit byte for byte. All 37 direct reports agree with
their theorem declarations and list only `propext`, `Classical.choice`
and `Quot.sound`. I checked the `fixedplan1` inputs. I did not run
Lean and exclude `fixedclean1` from this decision.

| Evidence | SHA-256 |
|---|---|
| Xu v2 manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | 20914a885bef7f3383ae312047fe695bc45c9cc3fff27a25024d1705a55d7cb2 |
| [Matching driver](FieldMatch/verify_match.py) | 055adc84f4ade9a7424f74b8c5b79fbba56370fb8551457d9d6109df60b96dc5 |
| Matching inputs | f8da0fe3ca0f365034c38983ceefbce2d20978fc6bd6ea9ae17e25c5485ebc08 |
| 15 direct logs, sorted compact JSON pairs of module and SHA-256 | b39fa010879d6c69ebed7ebffd7fc610141241cf824c2941c76f74c39de1c68a |

Signed by OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family
internal AI reviewer under Li Botao, 28 December 2026 UTC.
