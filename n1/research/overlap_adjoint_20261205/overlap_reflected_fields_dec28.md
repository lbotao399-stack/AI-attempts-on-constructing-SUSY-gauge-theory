# A scalar criterion for the spatial subtraction at fixed heat times

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
[Kai Xu, v2](https://arxiv.org/abs/2612.20720v2), lines 889–919 and 2071–2124.
Source SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.
Input `8d0eeb02e8404a1f0b73c82848d657604d37c96c`.

## 1. The equivalence

Let $H$ be the common Hamiltonian, $P_K$ its projection through energy
$K$, and $\Omega$ its ground vector. At separation $r=e^{-t}$ and
spatial unit direction $w$, write $+$ and $-$ for the sites $\pm rw/2$.
For the scalar $S$ with vacuum value $v$ and the odd current
component $a_n$ in the null direction $n$, the [restored product](FieldMatch/HeatInward.lean) is

$$
 \begin{aligned}
 A&=a_{n,+}(S_--v)+(S_+-v)a_{n,-}+v a_{n,+}+v a_{n,-}\\
  &=a_{n,+}S_-+S_+a_{n,-}.
 \end{aligned}
$$

Use the [polar series](FieldMatch/PolarDirection.lean) of the two
descendant words with their original reflection and spinor factors.
Write $P$ for its embedded field and $R(t,K)=P_K(A-P)P_K$ for the
compatible blocks. This notation uses cuts on the outside of each
product. No intermediate energy cut remains.

Assume the matched charges, split tests, graded labels, graph locality,
Hilbert cyclicity, site and parity hypotheses of
[fixed_pair_iff](FieldMatch/FixedPair.lean). The following are equivalent.
All powers in the three statements are existential nonnegative integers
and can differ.

1. For all sufficiently large $t$ the following limit is finite at
   **every** $0<s\le1$. For some $n$ the weighted integrand is
   integrable there and

   $$
    G(t,s)=\lim_{K\to\infty}\|e^{-sH}R(t,K)\Omega\|^2,\qquad
    \lim_{t\to\infty}\int_{(0,1]}s^n G(t,s)\,ds=0.
   $$

2. For some $k$,

   $$
    \lim_{t\to\infty}\sup_{K\ge1}K^{-k}\|R(t,K)\Omega\|=0.
   $$

3. For some $b$,

   $$
    \lim_{t\to\infty}\sup_{K\ge1}K^{-b}\|R(t,K)\|=0.
   $$

   With $l=b+1$ the dyadic reconstruction $Z(t)$ exists in operator
   norm for all sufficiently large $t$ and satisfies

   $$
    P_d Z(t)P_d=(1+H)^{-l}R(t,d)(1+H)^{-l}\quad(d>0),\qquad
    \|Z(t)\|\to0,\qquad \|R(t,d)\|\to0\quad(d>0).
   $$

The subscript on $a_n$ is independent of the integral power.
In particular the first test allows convergence slower than every
positive power of $r$.

## 2. From the vacuum to all columns

The [time layer](FieldMatch/FixedIntegral.lean)
$1/(2K)<s\le1/K$ has length $1/(2K)$ and inverse heat cost at most
$e$ on the band. Compression of the heat vector at any larger cut
recovers the smaller one by [compatibility](FieldMatch/FixedVacuum.lean).
Consequently

$$
 \|R(t,K)\Omega\|^2\le
   e^2(2K)^{n+1}\int_{(0,1]}s^nG(t,s)\,ds \qquad(K\ge1).
$$

This gives the second statement with $k=n+1$.

In the energy units $rH$ the two diamonds have radius $1/3$.
The common time shift and the final mollifier obey
$r/4+r/16<r/3$. For a point of order $m$ at rescaled energy $E$,
$r^m(1+E/r)^m=(r+E)^m\le(1+E)^m$.
The [separated product bound](FieldMatch/ShortGrowth.lean) at $E=rK$
and [restoration](FieldMatch/ShortInward.lean) give
$\|P_K A P_K\|\le C r^{-N}K^m$ for some $N\ge0,m$.

For each fixed $K\ge1$ the second statement now implies

$$
 \|r^{N+1}P_K P P_K\Omega\|
 \le CrK^m\|\Omega\|+r^{N+1}K^k\longrightarrow0 .
$$

Use the finite-dimensional [image of the local fields](FieldMatch/ShortPolar.lean)
on **all** $K\ge1$ at once. A fixed element killing the vacuum on
every cut vanishes. Indeed, apply [short separation](FieldMatch/ShortVacuum.lean)
to its constant family with zero damped vector, decay exponent two,
target exponent one and extra energy power five. At each fixed cut
the resulting bound tends to zero. The linear functionals of vacuum
evaluation thus separate the finite-dimensional image. By
[finite-dimensional duality](FieldMatch/ShortSpan.lean) each coordinate
of the rescaled subtraction tends to zero. The fixed representatives
have polynomial energy growth, hence by [FixedPrice](FieldMatch/FixedPrice.lean),
enlarging $B,N,m$,

$$
 \|R(t,K)\|\le B r^{-N}K^m\qquad(K\ge1).
$$

No estimate on the individual coefficients in a redundant list is used.

Choose $b\ge k$ with $b-m>4(N+1)$. If the third uniform bound fails,
[HeatPeak](FieldMatch/HeatPeak.lean) chooses along a sequence $t\to\infty$
a fixed $\varepsilon>0$ and moving $T$ with

$$
 1\le T\le r^{-1/4},\qquad
 \|R(t,T)\|>(\varepsilon/2)T^b,\qquad
 \|R(t,xT)\|\le2x^b\|R(t,T)\|\quad(x\ge1).
$$

Indeed $B r^{-N}T^{m-b}\le r$ eventually for $T\ge r^{-1/4}$.
Normalize the adjoint by $\|R(t,T)\|$ and take units $H/T$.
The second statement with tolerance $\eta\varepsilon/(2(1+j)^k)$
gives for every fixed integer $j\ge0$, eventually,

$$
 \frac{\|R(t,(1+j)T)\Omega\|}{\|R(t,T)\|}
 <\eta T^{k-b}\le\eta .
$$

The radius $rT/2$ tends to zero. [HeatLift](FieldMatch/HeatLift.lean)
uses simultaneous local approximation, the summable smeared column tails
and [D.5](../mass_gap_formal_20261227/LocalBounds/Bounded.lean).
The smeared compression must vanish although its norm is at least
$1/2$. This proves [FixedBand](FieldMatch/FixedBand.lean).
For eventual band bound $\varepsilon K^b$,
[dyadic reconstruction](FieldMatch/FixedControl.lean) gives
$\|Z(t)\|\le(1+4\cdot2^b)\varepsilon$. Compress at $\max(1,d)$
to recover the last limit.

## 3. Necessity and Xu's power estimate

Conversely for $E\ge0$ and $0<s\le1$,
$e^{-sE}(1+E)^l\le e\,l!s^{-l}$.
The [weighted reading](FieldMatch/FixedUpper.lean) gives

$$
 s^{2l}\|e^{-sH}R(t,K)\Omega\|^2
       \le (e\,l!\,\|Z(t)\|\,\|\Omega\|)^2 .
$$

The squared norm increases with the cut and decreases in $s$.
[FixedScalar](FieldMatch/FixedScalar.lean) takes the finite cut limit,
uses monotonicity for measurability and integrates the bound. This
proves the first statement with power $2l$.

For the stronger rate in Xu D.6 take $s=\sqrt r$ and put
$u_K=e^{-sH}P_K A P_K\Omega$, $v_K=e^{-sH}P_K P P_K\Omega$.
With $a$ the input dimension, $D,L$ the two truncation degrees,
$C\ge0$ and $\epsilon$ the loss in the replacement estimate, set

$$
 B(t)=Cr^{-2a-\epsilon}(r^{(D+1/2)/2}+r^{(L+1/2)/2}).
$$

Assume the two real limits in [HeatGram](FieldMatch/HeatGram.lean)
exist and satisfy

$$
 \lim_K(\|u_K\|^2-\|v_K\|^2)\le B(t),\qquad
 \lim_K(\Re\langle u_K,v_K\rangle-\|v_K\|^2)\ge-B(t).
$$

For $\min(D,L)+1/2\ge4a+2\epsilon+4p$ with $p>0$,
$\lim_K\|u_K-v_K\|^2\le3B(t)\le6Cr^{2p}$.
Nested compression gives the vector limit. [ShortControl](FieldMatch/ShortControl.lean)
also accepts its power bound directly. For every $0<\delta<p$,
some $b$ gives eventually $\|R(t,K)\|\le2r^\delta K^b$ for all
$K\ge1$ and $\|Z(t)\|\le2(1+4\cdot2^b)r^\delta$.

## 4. Scope and verification

[TraceExpansion](FieldMatch/TraceExpansion.lean) accepts either reflected
route or the earlier [angular continuation](overlap_trace_fields_dec28.md).
[TraceGap](FieldMatch/TraceGap.lean) uses the same two probe lists and
the same sector for both parities. The scalar convergence itself, the
Wilson and primitive hypotheses, field identifications, sector, charge,
stress, local graph, neutral and magnetic inputs still require proof for
the constructed theory. In particular these implications do not close
H1 or U1.

The intended application keeps the fitted massless SU(2) adjoint
Majorana half-overlap, periodic gauge links, four antiperiodic spin
axes, fixed smooth collar and orientation, zero angle, trivial imposed
center, positive exponent, all saturations and the original signed
denominator. Take the selected cutoff limit at fixed sufficiently
large selected period before the period limit.

The distinct same-family internal AI reviews by OpenAI Codex GPT-6
/root/heat_audit cover the [power estimate](reflected_review_dec28.md),
[short growth](short_reflected_review_dec28.md) and
[fixed integral](fixed_reflected_review_dec28.md) on the following commits.

| Proof | Commit | FieldMatch tree |
|---|---|---|
| Power | `56b4698ee984fbde013c45d023734148c2273ca3` | `efadcd52dcea127c6d045e01f5dee3391502cb90` |
| Growth | `e8a6f295ae9bc2a7ce0913b5184a162bb84a4d77` | `9efb411a8b224f9ff0008dd97ec6e21470c5d360` |
| Equivalence | `29032b6194f7f3b628e9963f8f1942fef83a4d17` | `8e2eb462a6dce60a8542e398e129f2259d4616ad` |

## 5. A second method at the same spatial boundary

The additional alternative in [TraceExpansion](FieldMatch/TraceExpansion.lean)
uses one derivative on the raw ordered product. Use the spherical direction
law $\mu$ and finite modes of [EquatorModes](FieldMatch/EquatorModes.lean).
On external cut $d$ let $f(t)=P_d A P_d$. For each smooth vector $x$
allow one fixed larger cut $e\ge d$ for the ordered product $a(t,u)$ at
unit direction $u$ in [EquatorFields](FieldMatch/EquatorFields.lean).
Keep the position sign in [UpperSphere](FieldMatch/UpperSphere.lean).

The [probe assumption](FieldMatch/MeridianProbes.lean) uses two sequences
of linear tests $T_i,B_i$ with

$$
 T_i(X)\longrightarrow\langle x,Xx\rangle,\qquad
 B_i(g)\longrightarrow\langle x,P_d g(w)P_d x\rangle .
$$

The limits test each fixed operator $X$ and each fixed sphere-continuous
operator function $g$. Each $T_i$ is continuous. In
[MeridianChart](FieldMatch/MeridianChart.lean) fix $i$. The linear tests
$L_s,M_s$ on such $g$ are continuous in $0\le s\le1$, with $L_0=B_i$
there. For all sufficiently large $t$ assume a continuous function $F$
with integrable derivative $D$ in the open interval, $F(0)=T_i(f(t))$,
and the following bound for every $g$. Let $r$ here denote any
nonnegative integrable majorant of $\|a(t,u)-g(u)\|$ on the upper cap,
with the inequalities understood almost everywhere. Require

$$
 \int_0^1\bigl(|F(s)-L_s g|+|D(s)-M_s g|\bigr)\,ds
               \le c_i \int r\,d\mu .
$$

This is a substantive hypothesis on the spatial and angular probes.
No derivative of $g$ enters. Neither convergence nor boundedness of
$c_i$ is needed. Integrate the derivative of $(s-h)F(s)$ for $0<h\le1$.
By [MeridianIntegral](FieldMatch/MeridianIntegral.lean),

$$
 \left|T_i(f(t))-\frac1h\int_0^h(L_s g+(s-h)M_s g)\,ds\right|
         \le \frac{c_i}{h}\int r\,d\mu .
$$

For the finite-dimensional polar family $S(v(t))$ on cut $e$,
[EquatorRows](FieldMatch/EquatorRows.lean) supplies such a majorant
with integral tending to zero by the two original Wilson estimates.
For every fixed $h=1/(j+1)$ the discrepancy thus tends to zero.
As $j\to\infty$ the linear means on each **fixed** $S(v)$ tend to
$B_i(S(v))$ by [MeridianLimit](FieldMatch/MeridianLimit.lean).
In finite dimension a pointwise limit of linear functionals lies
in their span, by the [double annihilator](FieldMatch/EquatorSpan.lean).
Apply this first to pairs $(T_i(f(t)),v(t))$. It gives

$$
             T_i(f(t))-B_i(S(v(t)))\longrightarrow0 .
$$

By [FiniteEndpoint](FieldMatch/FiniteEndpoint.lean) the spatial product
itself lies, up to a norm-vanishing remainder, in a fixed finite-dimensional
space. Apply the same argument to that part of $f(t)$ paired with $v(t)$,
now letting the **test index** $i$ vary. Nested projection and
[smooth diagonal separation](FieldMatch/TraceDiagonal.lean) give

$$
               \|P_d(A-P)P_d\|\longrightarrow0.
$$

This argument does not interchange either test limit with the separation
limit. It uses no bound on the radial coefficients. The actual transport
estimate for the physical product is open. The
[independent internal AI review](meridian_review_dec28.md) covers the
conditional implication including the strength of this assumption.

## 6. Reproduction

Use the [matching replay](overlap_angular_fields_dec28.md#reproduction)
with this checkout at `34f36ea679827ef4c992a52aa59e2c9c9071a1ac`,
FieldMatch tree `acc9674b57a959ac6240da5b7b25f2948087bf9a`.
The other three revisions are in §4. The following SHA-256 digests
are from the author's replays and are separate from the reviewers'
checks. Each extension row uses the same union. The extension rows
are successive versions of one graph.

| Stage | Modules | Reports | Inputs | Audit |
|---|---:|---:|---|---|
| Union | 1,267 | 6,219 | `9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0` | `45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf` |
| Power | 170 | 550 | `3094aa45886406fa722f30d6ff3bf4511eaf0e424e48b36f2464675f50ff0404` | `3a06e4ae9818e2893fab1e5c1411e72660ac7b069410e804b48292012b32dbf9` |
| Growth | 181 | 584 | `7fb8b663371f62ab92b3a8fc69432cd89c4845b30116671f2a127be43e0dd199` | `57001fd0bf03f4747a499077e1c43bb0afcbf1c1870eb3c97bb717d2b924fbfb` |
| Equivalence | 191 | 613 | `f8da0fe3ca0f365034c38983ceefbce2d20978fc6bd6ea9ae17e25c5485ebc08` | `27e4816bbcbb8381b39249c2156cd7ce67dde57ac3b58a02bec8a9168f76d7be` |
| Meridian | 201 | 632 | `0200f024a23055f06f57087c0101d3f1bb3e2330f513af5a9f12358a5eea8a80` | `a8e0dc961698e0352bcdf6537bd11792e38f8507554633e7052f42ecaa6d3a0b` |

Lean 4.19.0, commit `6caaee842e94`, `-j1 --trust=0`.
I ran the first two extensions against a previously rebuilt union.
I rebuilt the union and equivalence stage from scratch with two
workers, then ran the meridian extension with two workers using
`--union` on that fresh output. The final graph covers 1,468 modules
and 6,851 reports. The reported dependencies use only `propext`,
`Classical.choice` and `Quot.sound`. No grade change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
