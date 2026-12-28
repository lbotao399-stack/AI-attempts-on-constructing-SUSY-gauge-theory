# From six rotation identities to the spatial product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
[Kai Xu, v2](https://arxiv.org/abs/2612.20720v2), lines 1614–1684.
TeX SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.
Input `520461cc515b1f19e80e5ae788994bfef009235a`.
Proof `9497ad93b13307129f4fe9ec1721be270f162a42`.

## 1. Required identities

In [action_spatial_error](FieldMatch/ConeCovariance.lean), fix a spatial
unit vector $w$ and a nonnegative external energy cut $d$. Use the
[restored product and polar series](overlap_reflected_fields_dec28.md#1-the-equivalence)
at separation $e^{-t}$. The angular Wilson estimates with finite modes
and the radial finite expansion are retained. On the actual spatial
pair the latter follows from the integrated segment, the two radial
readings and [finite_endpoint](FieldMatch/FiniteEndpoint.lean).

For each smooth vector $x$ choose one cut $e\ge d$. Denote by $P_d$
the projection through $d$. Require probes $T_i,B_i$ converging on each
fixed operator $X$ to $\langle x,Xx\rangle$ and
$\langle x,P_d X P_d x\rangle$, respectively. Fix $i$. Let $A_t(v)$
be the tuple of values of [cap_product](FieldMatch/UpperSphere.lean)
on band $e$ at finitely many time-preserving orthogonal images of the
unit direction $v$. One such map fixes $w$. Apply $B_i$ to this component.

Require a complex subspace of continuous linear tests on tuples containing
this test. For every test $T$ in the subspace and coordinate unit vectors
$e_j,e_l$ with $j<l$ require another fixed test $B$ in the subspace with

$$
 d(T A_t)_v[(e_j\cdot v)e_l-(e_l\cdot v)e_j]=B(A_t(v))
$$

throughout the upper cap for all sufficiently large $t$.
[Ambient differentiability](FieldMatch/ConeCovariance.lean) follows
from the [ordered mixed differential](FieldMatch/EuclideanDifferential.lean).
For each $u$ in the open unit ball with positive time component put
$p_s=(1-s)w+su$ and $\gamma_u(s)=p_s/\|p_s\|$. Require the distinguished
test along this curve to tend as $s\downarrow0$ to $T_i$ applied to
[inwardU](FieldMatch/TraceExpansion.lean) at fixed sufficiently large
$t$. The threshold can depend on $u$. Only this one scalar trace enters.

## 2. Why the angular estimate suffices

Take any sequence tending to infinite $t$. The sum of rotated upper-cap
error majorants $r_t$ has vanishing integral against the direction law
$\mu$. For normalized ball volume $\nu$, [change of variables](FieldMatch/ConeSlice.lean)
in $u\mapsto p_s$ gives

$$
 \int d\nu(u)\int_0^1 s^4 r_t(\gamma_u(s))\,ds
 \le \int r_t\,d\mu .
$$

[Select](FieldMatch/ConeSequence.lean) a subsequence and one positive-time
$u$ for which the inner integral vanishes in the limit and the error
bound and integrability hold along the selected tail. By
[bilinearity](FieldMatch/ConePlanes.lean) and the [velocity](FieldMatch/ConeVelocity.lean)

$$
 \gamma_u'=\|p_s\|^{-2}\big((w\cdot\gamma_u)u-(u\cdot\gamma_u)w\big),
$$

the distinguished reading $F(s)$ and its first five derivatives in
the interior are continuous tests of $A_t(\gamma_u(s))$ with coefficients
smooth through the endpoints. Indeed a moving term $r(s)T$ contributes
$r'T+r\|p_s\|^{-2}B$ with $B$ for this plane. [Iterate](FieldMatch/ConeIterate.lean)
on a common tail.

Write $P(x,s)$ for the Taylor polynomial of $F$ through degree four
at $s$ evaluated at $x$. Then

$$
 \partial_s P(x,s)=(x-s)^4 F^{(5)}(s)/24.
$$

The continuous polar tuple and the selected weighted error make
$s^4 |F^{(5)}(s)|$ integrable. Integrate from $x>0$ to $1$ and use
$\mathbf1_{\{s>x\}}(s-x)^4\le s^4$. [Dominated convergence](FieldMatch/ConeExtension.lean)
gives $P(0,0+)=F(0+)$ without boundary data for the derivatives.
For $0<h\le1$, [integrate](FieldMatch/ConeMean.lean) the derivative
of $(s^5-h^5)P(0,s)$ to obtain

$$
 h^5 F(0+)=\int_0^h s^4\big(5P(0,s)+(s^5-h^5)F^{(5)}(s)/24\big)\,ds.
$$

Replace the raw tuple in these tests by the polar tuple. The error
vanishes for each fixed $h$. On every fixed polar input the normalized
integral tends to its distinguished reading as $h\downarrow0$.
[Finite-dimensional separation](FieldMatch/ConeReading.lean) puts the
endpoint difference functional on the scalar and polar parameters in
the span of the fixed-$h$ differences. Thus the discrepancy vanishes
on the subsequence even for unbounded polar coefficients.
[Exclude a violating sequence](FieldMatch/ConeEndpoint.lean) and
[repeat separation](FieldMatch/ConeProbes.lean) in $i$ on the radial
and polar spaces. [Smooth diagonal tests](FieldMatch/ConeFields.lean)
then give the operator norm limit on band $d$.

## 3. Verification and scope

The [independent internal AI review](cone_review_dec28.md) includes
a scalar counterexample to dropping the rotation identities. The review
covers the proof pin and direct reports. I separately ran the
[matching verifier](FieldMatch/verify_match.py) with Lean 4.19.0
`6caaee842e94`, `-j1 --trust=0`, `--jobs 2`, `--union` on the
[freshly rebuilt parent](overlap_reflected_fields_dec28.md#6-reproduction).
For standalone reproduction use the [full replay](overlap_angular_fields_dec28.md#reproduction).
The FieldMatch tree is `06f348b89cfe77abf7e4d5e7a4647488eb7a8070`.

| Stage | Modules | Reports | Inputs SHA-256 | Audit SHA-256 |
|---|---:|---:|---|---|
| Union | 1,267 | 6,219 | `9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0` | `45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf` |
| Matching | 224 | 704 | `8c72bd7d31e3cc6b5fd293bb02b496a9c964845f43136c44c392f8f3e2a3bdb7` | `dc9b92d9c645a4dd86d3896dd15e3121577107c269b2690bc91155071fae01cc` |

The 1,491 modules and 6,923 reports passed. Only `propext`,
`Classical.choice` and `Quot.sound` occur. I repeated `--sources-only`
after integrating main. This is one alternative in [trace_site](FieldMatch/TraceExpansion.lean)
for [gap_of_trace_fields](FieldMatch/TraceGap.lean). The physical
boundary trace, rotation test space, Wilson estimates, segment readings,
sector, charges, stress and magnetic inputs still require construction.
No grade change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
