# The spatial product from angular averages and a polynomial disk bound

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
Input `05722ae906617775578aa4c81c2ddeda4671609b`.
Proof `d12a9a929f2145942d369f3a3b760aa312bb4600`.
[Kai Xu, v2](https://arxiv.org/abs/2612.20720v2), source SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`,
lines 889–919, 1636–1696 and 2071–2124.

## 1. The open upper hemisphere

Use the actual ordered products, spatial reflection, primitive integrals
and band tests of the [spatial proof](overlap_spatial_fields_dec28.md).
For each of the two polar rows [DescendantWord](FieldMatch/DescendantWord.lean)
bounds the operator error on a fixed band by a majorant with integral
tending to zero for the radial direction law. No rate is needed here.

Fix a test. Take the arcs of [CapReadings](FieldMatch/CapReadings.lean)
with a common initial point, variable endpoint and continuous readings
of the two primitive coefficient lists. The exact arc difference,
both primitive expansions and the finite angular modes give the
combined tested error at direction $w$ in the form

$$
 c(t)(v(w))+e(t,w),\qquad \lim_{t\to\infty}e(t,w)=0
 \quad (w_0>0).
$$

Here $t$ is the negative logarithm of the separation. The coefficient
vector $v$ is continuous on the open upper hemisphere with values in
one finite-dimensional space and $c(t)$ is linear. Along any sequence
tending to infinity, [CapErrors](FieldMatch/CapErrors.lean) chooses one
subsequence on which the two original errors tend to zero almost
everywhere. For those times $t_j$ the set

$$
 \{x\mid \lim_{j\to\infty} c(t_j)(x)=0\}
$$

is a linear subspace, hence closed. The radial law has full support
there. Thus the subspace contains $v(w)$ everywhere on this hemisphere.
[CapExtend](FieldMatch/CapExtend.lean) rules out every failing sequence.
[CapDisplacement](FieldMatch/CapDisplacement.lean) applies the result
to the combined tested residual. Individual row norm convergence at
each direction and uniform convergence up to the equator remain separate.

## 2. Sampling at the equator

Fix a unit spatial $w$, a sufficiently low positive band, one probe
and a smooth vector. In [TraceFields](FieldMatch/TraceFields.lean)
$f(t,\cdot)$ is the diagonal matrix element of the subtracted upper
product, extended by zero outside positive time. The number $g(t)$
is the diagonal of the original inward spatial product minus the
polar series evaluated at $w$ on this same band.

Assume an integrable majorant of $|f(t,\cdot)|$ with integral at most
$C\exp(-\delta t)$ for some $\delta>0$. Assume also the following
continuation. On a fixed set $S$ of positive four-volume in the unit
ball with $v_0>0$, for all sufficiently large $t$ and all $v\in S$,
there is a holomorphic $F$ on the disk of radius $R>0$ with

$$
 \begin{aligned}
  F(0)&=g(t),\\
  F(u)&=f(t,\mathrm{radial}(w/2+uv))\quad(0<u<R),\\
  |F(z)|&\le A\exp(Nt)\quad(|z|<R).
 \end{aligned}
$$

Here $\mathrm{radial}$ divides by the Euclidean length away from zero.
The constants and $S$ may depend on the band, probe and vector.
The equality at zero is part of the hypothesis. No decay of $g$ is assumed.

Put $\rho=\exp(-\delta t/8)$ and fix an integer $n>\max(0,8N/\delta)$.
For a tolerance $\varepsilon>0$ write $E$ for the directions where
$|f(t,\cdot)|\ge\varepsilon$, $\mu$ for the radial probability
and $B$ for the unit ball. For $1\le k\le n$ and $n\rho\le1/2$,
[TraceVolume](FieldMatch/TraceVolume.lean) gives

$$
 \begin{aligned}
 \mathrm{vol}\{v\in B\mid \mathrm{radial}(w/2+k\rho v)\in E\}
 &\le (k\rho)^{-4}\mathrm{vol}(B)\mu(E)\\
 &\le \frac{C\mathrm{vol}(B)}{k^4\varepsilon}\exp(-\delta t/2).
 \end{aligned}
$$

By [TraceSamples](FieldMatch/TraceSamples.lean) one $v\in S$ eventually
works at all $n$ samples. Take $n\rho<R/2$. Iterating Cauchy's inequality
on nested disks gives $|F^{(n)}|\le C_n A\exp(Nt)$ on the half disk.
The [forward difference](FieldMatch/TraceDifference.lean) of order $n$
is bounded by $\rho^n$ times this derivative bound. The absolute
coefficients away from zero add to $2^n-1$. Therefore

$$
 |g(t)|\le C_n A\exp((N-n\delta/8)t)+(2^n-1)\varepsilon ,
 \qquad \lim_{t\to\infty}g(t)=0 .
$$

[TracePower](FieldMatch/TracePower.lean) proves this implication.
[TraceLimit](FieldMatch/TraceLimit.lean) also accepts a bound on the
derivative on the real segment together with the scaled exceptional
measure bound.

## 3. The original spatial band

Each of the two radial primitives has a finite expansion and an
integrable remainder in the supplied weighted space. The integral
of its remainder through the final radius differs from the full
integral by a norm tail tending to zero. The full integral contributes
one fixed vector. The exact inward segment therefore places the
spatial residual in a fixed finite-dimensional operator space up
to a norm error tending to zero, by [FiniteEndpoint](FieldMatch/FiniteEndpoint.lean).
Smooth diagonals separate this space by complex polarization and
density, without a symmetry assumption. Their restrictions span its
dual. [TraceDiagonal](FieldMatch/TraceDiagonal.lean) now gives norm
convergence on the fixed band. It requires no uniformity in the vector.

[TraceExpansion](FieldMatch/TraceExpansion.lean) recovers the initial
identity at unit separation. In [TraceGap](FieldMatch/TraceGap.lean)
the two finite probe lists are chosen first. One set of modes, first
primitives, cuts and two resulting operator families works on their
union. The second primitive and frame can depend on the probe. The
conclusion gives the same strictly positive threshold on the whole
given sector in both parities as in the [angular proof](overlap_angular_fields_dec28.md).

The angular power and the matching holomorphic disk are additional
sufficient inputs. Establishing them for the original subtractions
remains open. The finite modes, primitive expansions and identifications,
weighted bounds, tensor and boost laws, graph locality, continuum sector,
stress and current matching, neutral and magnetic inputs are retained.
The intended application uses the fitted massless SU(2) adjoint Majorana
half-overlap, four antiperiodic spin axes and periodic gauge links, zero
angle, trivial imposed center, fixed orientation and smooth collar,
positive exponent, all saturations and one original signed denominator.
Take the selected cutoff limit at fixed period before the period limit.
H1 and U1 remain open.

## 4. Verification

Run the [reproduction commands](overlap_angular_fields_dec28.md#reproduction)
at `d12a9a92` in a full clone with the listed pins.
I checked the source plan and ran `verify_match.py` with `--jobs 1`
and `--union` pointing to the previously rebuilt identical parent.
Lean 4.19.0, `6caaee842e94`, `--trust=0`. The 23 new modules give
63 additional reports. All 6,667 reports use only `propext`,
`Classical.choice` and `Quot.sound`.

| Checked graph | Modules | Reports | SHA-256 of inputs | SHA-256 of audit |
|---|---:|---:|---|---|
| Parent union | 1,267 | 6,219 | `9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0` | `45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf` |
| Matching extension | 141 | 448 | `bac400d3bbe4b92fb7d2c2412f01ca87406aa152cd8377e57dd204adad55ad94` | `65a03cdf250840655b35ead67b3a8b3ca30cfd4a370ade553f35100573a19671` |

The [distinct same-family internal AI review](trace_review_dec28.md)
by OpenAI Codex GPT-6 /root/heat_audit covers the implication and
direct logs. I performed the subsequent extension replay. No grade change.
