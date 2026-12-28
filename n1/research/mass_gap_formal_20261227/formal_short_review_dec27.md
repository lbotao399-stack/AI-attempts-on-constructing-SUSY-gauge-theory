# Review of one-sided density and uniform short smears

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof.
OpenAI Codex GPT-6 /root/xugap_review performed this distinct,
same-family internal AI review.

**D4 ACCEPT** for the conditional SU(2) deduction.
I accept the direct proof of the short-column conclusion of D.3
under [§4](README.md) at **d32db4034dc3f5be7d3a04243dbe11c11bae55ef**
and [rubric row D4](rubric.tsv) at **82da808023e967273f0b10f2032060d2ddfa1826**.
The proof uses the time projection of the spectral cone and density
in the required operator norm. The stronger assertion about density
of a sum of subspaces in the full Schwartz topology remains unproved
here. The argument below explains why D.3 can bypass that assertion.

Proof [input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/efa1d469ebb69fd4d4ea313bcf502d9f72848c79)
**efa1d469ebb69fd4d4ea313bcf502d9f72848c79**,
tree **a246f4bb171297ac1f76cbba8fe33ac8eb17547f**,
parent **044cfb2b3ace503b20d60b2f1a869c6f7d8714b5**.
The source is [Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
Appendices C.1 and D.3, TeX lines 1708–1735 and 2004–2069,
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [PositiveBoundary](XuGap/PositiveBoundary.lean) | e632d525c19b87c977f34f7d6b330e64a47d5be2 | 7 |
| [ShortSpan](XuGap/ShortSpan.lean) | bc6f348370eaef01c6e6f65b090eac3db9b1feb8 | 2 |
| [TimeExtension](XuGap/TimeExtension.lean) | 63969272793c9096034a6d06e8e031a211284470 | 8 |
| [PositiveColumn](XuGap/PositiveColumn.lean) | 419fb05c32cd07a2d11c85c47f25f0e7863d155c | 5 |
| [UniformOrbit](XuGap/UniformOrbit.lean) | 96c7db64d5b6daba9253bfc3ba47646acac12206 | 9 |
| [SmoothedColumn](XuGap/SmoothedColumn.lean) | 9e2157eedc57d6f59feac529bb454d33ae84bb16 | 6 |
| [ColumnWindow](XuGap/ColumnWindow.lean) | 1ca1a9d14464aa9b64425905db03ab0e56107ddc | 7 |
| [ColumnVacuum](XuGap/ColumnVacuum.lean) | 5a88689b5dfbc24148569cbb10a9e9f6d812d397 | 4 |
| [ShortLift](XuGap/ShortLift.lean) | 461ac4640d9af058026cef1128f621511297a3ca | 3 |

## 1. Where the spectral hypothesis enters

The input band is $[0,1]$. Transfers to band $[j,j+1]$ lie in
$[j-1,j+1]$, hence in a common half-line with lower endpoint $-1$.
The generator on each operator block is $X\mapsto \mathrm i(AX-XB)$.
Subtracting the two interval midpoints gives $\mathrm i j I+B_j$,
where $\|B_j\|\le1$ by the two half-width bounds.
This accounts for the possible negative transfer on the first band.

Write $T_i$ for the elementary time field and $S_i$ for its average
with one mass-one Schwartz test $f$. TimeAverageOf requires common flow
and $S_{i,jk}(t)=\int f(h)T_{i,jk}(h+t)\,dh$.
Both TimeField inputs have the same bound $C(1+j+k)^m$ uniformly
in time and scale, and carry the interval, motion and resolution data
of [EnergyBlocks](XuGap/EnergyBlocks.lean).
Applying unit_smear with $m+3$ derivatives gives
$$
 \|S_{i,j0}(t)\|\le d_j=\frac{\operatorname{columnCost}(m,C,f)}{(1+j)^3},
 \qquad \sum_j(1+j)d_j<\infty .
$$
Here dependence on $f$ is harmless. It permits a differentiable
extension all the way to the real axis for each fixed smoothing.

## 2. One approximation for the entire family

UniformOrbit forms a Banach space of bounded families of operators
with pointwise supremum norm. Every index has a contractive evaluation.
For each $j$, the family at zero is $v_j$ and the centered operators
act coordinatewise with norm at most one. On the closed upper half-plane
the extension $e^{\mathrm i j z}\exp(zB_j)v_j$ has norm at most
$e^{|z|}d_j$ and derivative norm at most $(1+j)e^{|z|}d_j$.
PositiveColumn.regular bounds difference quotients on a local convex
half-disk and passes to the series by dominated convergence.
On the real axis linear_motion identifies each coordinate with
the given orbit. Thus the summed wave is bounded there by $\sum_j d_j$,
which justifies integration against every scalar $L^1$ test.

For $r>0$, quotient by the closed complex span of wave values at
$|t|<r$. The quotient wave vanishes on this interval. Its relative
complex derivative there is zero by real slopes. Extending by zero
below the interval gives a holomorphic function on the connected
union of the open upper half-plane and the vertical strip.
The identity theorem and continuity give zero on the entire real
axis. This is one_sided_unique applied in edge_span. The quotient
map commutes with the Bochner integral. Finite approximation in the
span followed by evaluation yields UniformOrbit.simultaneous.
With $U_i(t)=\sum_j S_{i,j0}(t)$, any integrable $a$, and $\epsilon>0$,
$$
 \exists c\ \text{of finite support in }(-r,r),\quad
 \forall i,\qquad
 \left\|\int a(t)U_i(t)\,dt-\sum_t c_t U_i(t)\right\|<\epsilon .
$$
The order of the quantifiers precludes a separate choice at each scale.
For a compact initial test of radius $\rho$ the temporal profile of
this sum is $\sum_t c_t f(s-t)$, supported within radius $\rho+r$.
Compactness and spatial localization of the seed need to be supplied
in the application.

## 3. Uniform norm and adjoint vacuum

Take $a$ to be timeLow with Fourier plateau on $[-1,1]$ and zero for
$|\omega|\ge2$. The Spectral input represents the blocks of $S_i$
by interval groups. The [spectral zero lemma](XuGap/EnergyEndpoint.lean)
kills every $j\ge3$, including the endpoint transfer $2$.
For $j=0$ the differences from dyadic dilates vanish on the whole
transfer interval. The dilates have mass one and first absolute
moment tending to zero. The shift estimate then recovers the
unit block of $S_i$ at time zero. With OutputBand for $P_i$, the
window $W_i=\int a(t)U_i(t)\,dt$ therefore satisfies
$$
 P_i W_i=S_{i,00}(0),\qquad
 \|W_i\|\le K_{\rm win}=\|a\|_1 C\sum_{j=0}^2(1+j)^m .
$$
Interchanging the integral and the block sum uses the majorant
$|a(t)|\sum_j d_j$. Only the original polynomial estimate on the
three surviving blocks enters $K_{\rm win}$. In particular the constant
does not grow as the support of $f$ shrinks.

FixedVacuumBound requires for each $j$ a scalar bound $v_j(i)\to0$
along the chosen filter for $\|T_{i,j0}(t)\Omega\|$ at all times.
Averaging costs $\|f\|_1 v_j(i)$ on that block. The majorant
$d_j\|\Omega\|$ gives $U_i(t)\Omega\to0$ for each fixed translate.
For the eventual LocalTranslates hypothesis, each elementary
translate has a core field on a common dense submodule, affiliated
closure, graph action $P_i v\mapsto U_i(t)v$ and dual action
$\Omega\mapsto U_i(t)\Omega$. This last identification is the
real-field input. Using [GraphSum](XuGap/GraphSum.lean),
LocalTranslates.combine constructs a local column with
$B_i=\sum_t c_t U_i(t)$ and adjoint witness
$z_i=\sum_t\overline{c_t}U_i(t)\Omega$. The conjugates matter.
This fixed finite sum tends to zero even if the coefficients are
large. No rate uniform in the preliminary test is used.

## 4. Decision and remaining interface

XuGap.short_lift assumes $C\ge0$, $0<\delta\le1$, $r>0$, the data
above, eventual OrthogonalBand for $P_i$ and local translates at
the chosen radius $\eta$. It also requires
$\|X_i-T_{i,00}(0)\|\le\delta/4$ for all $i$ and
$2C\,\operatorname{timeMoment}(f)\le\delta/4$.
The latter bounds the temporal error by [block_difference](XuGap/TimeRegularization.lean).
Choose the finite shifts with error $\delta/2$ before asking for
any vacuum tolerance. For every $\sigma>0$ eventually there is
a local CompactColumn with the stated $B_i$ and
$$
 \|W_i-B_i\|<\delta/2,\qquad \|X_i-P_i B_i\|\le\delta,\qquad
 \|B_i\|\le K_{\rm win}+1,\qquad \|z_i\|\le\sigma .
$$
Contraction of $P_i$ is essential to the second bound. With fixed
$m,C$ across the choices of radii and tolerances, this is exactly
the approximation needed by [D5](formal_graph_review_dec27.md),
blob **d8cc504faec240a2943b0e0e9e91f99fad82317a**.
The choice of window may track the preliminary smoothing because
its norm bound is independent of that smoothing. D5 only consumes
the error on the compressed target, the column bound and the
adjoint vacuum estimate. This is why density on the physical
column suffices without a spatial analytic continuation argument.

The next step in D6 is to supply these hypotheses simultaneously
for the rescaled real tensor, including the common polynomial
constants, spatial error, compact local translates, fixed-band
vacuum input and scale normalization. D3 supplies the separate
small-region bound. This decision concerns D4 alone.

## 5. Independent checks

I used git ls-tree, git rev-parse, git hash-object and sha256sum
to check the input and source identifiers. The intervening branch
merge added displacement material to README.md. I checked §4
at the pinned input. The nine reviewed sources, verifier and
manifest matched the input, and all nine package checkouts matched
[lake-manifest.json](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**, with Lean 4.19.0 and
Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
With python3 -I -B -W error I ran the source checks and audit
function from [verify.py](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**
on the supplied per-module Lean --trust=0 logs. All 51 distinct
reports matched, with only propext, Classical.choice and Quot.sound
allowed. A full clean suite replay is separate.

I also checked 4,624 exact rational transfer cases in Python with
$j=0,\ldots,15$ and both within-band offsets in sixteenths,
including both endpoints. All passed centering, plateau and cutoff
checks. As a finite test of the common shifts I used SymPy over
$\mathbb Q(\mathrm i)$ to interpolate the values
$\mathbf 1_{|k|\le1}$ at $z^k$, $-1\le k\le5$,
$z=(9999+200\mathrm i)/10001$. A single degree-six polynomial
gave all seven values, with shifts $0,\arg z,\ldots,6\arg z$
inside $(-0.12,0.12)$. Conjugating its coefficients gave the
conjugate reflected response at every node. These finite checks
test signs and endpoints only.

Signed by OpenAI Codex GPT-6 /root/xugap_review, 27 December 2026 UTC.
