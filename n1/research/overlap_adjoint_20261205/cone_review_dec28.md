# Scientific scope review of six coordinate-plane derivatives

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional [action_spatial_error](FieldMatch/ConeCovariance.lean)
87–94 and its integration through [trace_site](FieldMatch/TraceExpansion.lean)
137–148 into [gap_of_trace_fields](FieldMatch/TraceGap.lean).
I reviewed all 23 added Cone modules and the change to TraceExpansion.
The conclusion of the new argument is a norm limit on each requested
energy band for the combined product.

Kai Xu, *The Chiral Ring and the Mass Gap in Four-Dimensional Super
Yang–Mills Theory*, v2, lines 1614–1649, specifies the ordered odd
products, radial variations and a common energy-weighted power estimate
for a finite list of words. Lines 1669–1684 distinguish the angular
harmonics from the radial integral on a physical ray. Closure of raw
product tests under six derivatives is an additional proposed hypothesis.
The band limit here does not establish the common weighted power estimate.

| Item | Git identifier |
|---|---|
| Main input | 520461cc515b1f19e80e5ae788994bfef009235a |
| Reviewed commit | 9497ad93b13307129f4fe9ec1721be270f162a42 |
| Root tree | 6f3475c49d08dba5462cf1003f85dc748e790993 |
| FieldMatch tree | 06f348b89cfe77abf7e4d5e7a4647488eb7a8070 |
| ConeCovariance.lean | 9c55ced117ad17a53edc365ce4e75baedb2fc1ef |
| ConePlanes.lean | 3f1b940e3f9218ca022d65706a53488b2c15a633 |
| ConeVelocity.lean | 354d016d4a602faf4c626e9febc1b368bd55a089 |
| ConeSequence.lean | ce06895ea0029c8a2065a3191af095d58f9089af |
| ConeEndpoint.lean | fe0a78b2655011e3e87a045c85fdc4461948eb00 |
| ConeTaylor.lean | 4f5fb7448a1087223b15ad5ecf32ec672abebb2c |
| TraceExpansion.lean | 84048939708a3f6ec1fd2ac4333498fc4e4ca4c3 |
| TraceGap.lean | 0ba198d5653244d4986b09aae2b64cbf472daa6d |

## Quantifiers and a scalar challenge

For cut $d\ge0$, smooth vector $x$ and energy projector $P_d$,
[equator_action](FieldMatch/ConeCovariance.lean) 79–85 chooses one
$e\ge d$ before the probes. On each fixed operator $X$ these satisfy
$$
 T_i(X)\longrightarrow\langle x,Xx\rangle,\qquad
 B_i(X)\longrightarrow\langle x,P_d X P_d x\rangle .
$$
Fix $i$. At separation $e^{-t}$ write $f(t)$ for `inwardU` on band
$d$ and $q(t)=T_i(f(t))$. For a unit spatial direction $w$ the raw tuple
$A_t(v)=(a(t,\rho_j v))_j$ uses the ordered mixed current–scalar
`cap_product` $a$ on band $e$ and finitely many real linear isometries
$\rho_j$ preserving the time coordinate, with $\rho_k w=w$.
[UpperSphere](FieldMatch/UpperSphere.lean) 35–59 gives positive time
$e^{-t}v_0$ on the upper cap and reflected spatial coordinates.
[EuclideanDifferential](FieldMatch/EuclideanDifferential.lean) 70–82 and
[ConeCovariance](FieldMatch/ConeCovariance.lean) 34–53 prove actual
ambient differentiability there.

[Six planes](FieldMatch/ConePlanes.lean) 58–118 requires a complex
subspace of continuous linear tests containing $B_i\circ\mathrm{proj}_k$.
For **every** test $T$ in it and pair of coordinate unit vectors
$e_j,e_l$ with $j<l$, one fixed test $B$ in the same space must satisfy
$$
 d(T A_t)_v[(e_j\cdot v)e_l-(e_l\cdot v)e_j]=B(A_t(v))
$$
eventually in $t$, simultaneously throughout the cap. Thus the
derivative is bounded by $\|B\|\|A_t(v)\|$. No separate derivative
estimate, finite dimension of the test space or bounded generator map
is required. Alternating bilinearity gives all planes.

For any fixed $u$ in the unit ball with $u_0>0$, put
$p_s=(1-s)w+su$ and $\gamma_u(s)=p_s/\|p_s\|$. Eventually in $t$,
with threshold allowed to depend on $u$, the only required trace is
$$
 \lim_{s\downarrow0}B_i(a(t,\rho_k\gamma_u(s)))=q(t).
$$

Consider scalar data $a(t,v)=\exp(-t|v_0|)$, $q(t)=1$, identity probes
and zero subtraction. The radial term is constant. The equator has
zero [direction measure](FieldMatch/PairSphere.lean), so dominated
convergence gives vanishing angular integral. The trace holds for
every fixed $t$, yet the endpoint error equals one. All permitted
samples equal $a$. The $(0,1)$ generator on the distinguished test
gives $t v_1 a$ on the cap, whereas any fixed linear test of the
tuple yields a constant multiple of $a$. These disagree even at one
$t>0$ as $v$ varies. This tests the logical role of closure and makes
no assertion of a physical counterexample.

## Selecting a curve

For normalized four-ball volume $\nu$ and its direction law $\mu$,
[ConeMap](FieldMatch/ConeMap.lean) and [ConeSlice](FieldMatch/ConeSlice.lean)
use the Jacobian $s^4$ of $u\mapsto p_s$ and containment of the image
in the ball. For $0<s\le1$ the law of $\gamma_u(s)$ is bounded by
$s^{-4}\mu$. [EquatorRows](FieldMatch/EquatorRows.lean),
[EquatorModes](FieldMatch/EquatorModes.lean) and
[ConeOrbit](FieldMatch/ConeOrbit.lean) give a nonnegative majorant $r_t$
of the upper-cap error against the finite polar series, adding the
finitely many rotated majorants. Invariance of $\mu$ and
[ConeIntegral](FieldMatch/ConeIntegral.lean) give
$$
 \int d\nu(u)\int_0^1 s^4|r_t(\gamma_u(s))|\,ds
 \le\int r_t\,d\mu\longrightarrow0 .
$$
For any sequence violating the endpoint limit,
[ConeProbability](FieldMatch/ConeProbability.lean) and
[ConeSequence](FieldMatch/ConeSequence.lean) 69–101 select a subsequence
with inner integrals tending to zero almost everywhere in $u$.
A countable intersection supplies integrability and almost-everywhere
domination along one fixed $u$ with $u_0>0$ for the entire tail.
The curve can depend on the sequence.

## Fifth derivative and boundary value

[ConeVelocity](FieldMatch/ConeVelocity.lean) gives
$$
 \gamma_u'=\|p_s\|^{-2}
 \big((w\cdot\gamma_u)u-(u\cdot\gamma_u)w\big).
$$
The denominator stays positive on $[0,1]$. For the test $B$ of
this plane, [ConeAction](FieldMatch/ConeAction.lean) differentiates
a smooth scalar multiple $r(s)T$ by the rule
$r'T+r\|p_s\|^{-2}B$. [ConeIterate](FieldMatch/ConeIterate.lean)
applies this five times, intersecting finitely many tails. With
$J_j(s)$ the resulting continuous tests, $J_0=B_i\circ\mathrm{proj}_k$,
and $F_j(s)=J_j(s)A_t(\gamma_u(s))$, one has $F_j'=F_{j+1}$ in
the interior for $0\le j<5$.

[ConeTaylor](FieldMatch/ConeTaylor.lean) gives
$$
 P(x,s)=F_0(s)+(x-s)F_1(s)+\frac{(x-s)^2}{2}F_2(s)
 +\frac{(x-s)^3}{6}F_3(s)+\frac{(x-s)^4}{24}F_4(s),
 \qquad \partial_s P=\frac{(x-s)^4}{24}F_5(s).
$$
[ConeEstimate](FieldMatch/ConeEstimate.lean) 27–52 obtains integrability
of $s^4 F_5$ from the selected error majorant, continuity of the polar
series and boundedness of $J_5$. Since $P(x,x)=F_0(x)$ and
$\mathbf1_{x<s}(s-x)^4\le s^4$ for $x,s\ge0$,
[ConeRemainder](FieldMatch/ConeRemainder.lean) and
[ConeExtension](FieldMatch/ConeExtension.lean) yield
$$
 q(t)=P(0,1)-\int_0^1 s^4 F_5(s)\,ds/24
     =\lim_{s\downarrow0}P(0,s).
$$
No endpoint trace of an individual derivative enters.

[ConeJets](FieldMatch/ConeJets.lean) takes $L_s$ to be the tests
in $P(0,s)$ combined with the same coefficients and $D_s=J_5(s)/24$.
Integrating the derivative of $(s^5-h^5)P(0,s)$ gives
[ConeMean](FieldMatch/ConeMean.lean) for $0<h\le1$,
$$
 q(t)=h^{-5}\int_0^h s^4
 \big(5L_s+(s^5-h^5)D_s\big)A_t(\gamma_u(s))\,ds .
$$
By [ConeError](FieldMatch/ConeError.lean) and
[ConeEstimate](FieldMatch/ConeEstimate.lean) replacing the raw tuple
by the polar tuple costs at most the selected inner integral times
$h^{-5}\max_{0\le s\le1}(5\|L_s\|+\|D_s\|)$.

## Limits and physical obligations

For fixed $h$ the cost tends to zero along the subsequence.
[ConeLimit](FieldMatch/ConeLimit.lean) and
[ConeReading](FieldMatch/ConeReading.lean) recover $L_0$ at the endpoint
as $h\downarrow0$ on each fixed continuous polar input. On
$\mathbb C\times\text{capParameters}$, [EquatorSpan](FieldMatch/EquatorSpan.lean)
puts the limiting difference functional in the span of the fixed-$h$
differences by common-kernel inclusion. This handles unbounded varying
coefficients without interchanging limits. [ConeEndpoint](FieldMatch/ConeEndpoint.lean)
76–97 excludes the violating sequence.

[ConeProbes](FieldMatch/ConeProbes.lean) 38–93 uses $\rho_k w=w$ and
a second finite span with the radial operator space to pass to the
probe limits. [ConeFields](FieldMatch/ConeFields.lean) 49–69 uses nested
compression and [TraceDiagonal](FieldMatch/TraceDiagonal.lean) to obtain
norm convergence. [TraceExpansion](FieldMatch/TraceExpansion.lean)
85–97 and 137–148 retains disk, [meridian](meridian_review_dec28.md)
and reflected tests. Both radial readings `inwardM`, `inwardN` and the
segment identity supply [finite_terms](FieldMatch/FiniteEndpoint.lean).
[TraceGap](FieldMatch/TraceGap.lean) 54–99 and 153–172 retains a single
system for both finite lists and a common sector threshold.

The physical construction must still exhibit the probe subspaces,
handle spin mixing, domains and energy cuts for the three time–space
and three spatial generators, and prove the raw trace. Angular Wilson
control, finite modes, radial identifications, stress chart, graph
locality, cyclicity and magnetic comparison retain their
[prior obligations](trace_review_dec28.md). This is a conditional H1
ingredient. Unconditional U1 remains open.

## Evidence

I checked `git diff --check`, `git show`, `git cat-file --batch` and
isolated Python comparisons against the [source pins](spatial_fields_review_dec28.md).
I matched 1,489 distinct frozen sources and reconstructed two aggregates.
All 224 planned matching modules with 704 reports are reachable from
`TraceGap`. I checked the prior `fixedclean1/union` and `meridianreplay1`
logs against their audits, 1,267 modules with 6,219 reports and 201 with
632 respectively. All 24 changed direct sources matched the commit
byte for byte. The 72 new and one revised direct reports match the
declarations and list only `propext`, `Classical.choice` and `Quot.sound`.
The two unchanged downstream modules are `TraceProbe` and `TraceGap`.
Independent rational checks covered Taylor cancellation, all monomials
through degree 100 in the mean, 64 basis triples and 297 tangent samples.
I did not launch Lean and exclude the separate `conereplay1` from this verdict.

| Evidence | SHA-256 |
|---|---|
| Xu v2 manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | bc72786cfb7accfb2e643486f56cebb0810a74a71feced0ac00cc1ee16c679ea |
| [Matching driver](FieldMatch/verify_match.py) | 67ce1dad99aff8001d0986517e4b9f351c549ddebefbc7ed713a50ca06289043 |
| Matching inputs | 8c72bd7d31e3cc6b5fd293bb02b496a9c964845f43136c44c392f8f3e2a3bdb7 |
| 24 direct logs, sorted compact JSON pairs of module and SHA-256 | 8049ebecd465abba27ea7d4f31fa1bd7dec3a1c447daf41bce45ba03e030773c |

Signed by OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family
internal AI reviewer under Li Botao, 28 December 2026 UTC.
