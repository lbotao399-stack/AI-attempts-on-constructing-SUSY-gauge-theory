# The spacelike boundary of the actual ordered product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
[Kai Xu, v2](https://arxiv.org/abs/2612.20720v2), lines 1614–1684.
TeX SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.
Input `56ac28d2bede29a7f9fa898d5d4057b89634d481`.
Proof `df98470f6730ed87a339ef968d4c66b1864df4a4`.
FieldMatch tree `95b7bb2f320db742d8aaf0f6f2e082ddce720da6`.

## 1. Boundary value

Fix a spatial unit direction $w$, logarithmic separation $t\in\mathbb R$
and energy cut $d>0$. Use the spinor and site pair of
[trace_probe](FieldMatch/TraceProbe.lean). For **every** approach
$u\to w$ with $u_0>0$, [edge_probe](FieldMatch/EdgeProbes.lean) proves

$$
\lim_{u\to w,\ u_0>0}
\left\|\operatorname{cap\_product}(C,\varphi,z,d,t,u)
          -\operatorname{inwardU}(x,d,t)\right\|=0.
$$

Here $C$ is the common field chart, $\varphi$ the scalar, $z$ the
normalized spinor and $x$ the smoothed site data. The norm is the
operator norm. The two terms in the boundary product place the current
and scalar at displacements $e^{-t}w/2$ and $-e^{-t}w/2$, in both
assignments. Each scalar is restored from its centered representative
by adding $v\,1$, with $v$ its vacuum reading. The scalar is even.
There is no exchange sign between these two fields.

Inputs are locality for the resolved fields, the common motion, spectrum,
charges and point chart, compact test matching and the single-field
spin, scalar, identity and parity data in [edge_probe](FieldMatch/EdgeProbes.lean).
The theorem itself uses no Wilson expansion or angular hypothesis.
The intermediate [edge_spacelike](FieldMatch/EdgeSpacelike.lean) applies
to any strictly spacelike pair with commuting grades and arbitrary
moving centers converging to the chosen sites.

## 2. Locality and the diameter

Write $P_d$ for the spectral cut and $H$ for the energy operator.
For fixed smeared operators $X,Y$, [uniform boundedness](FieldMatch/EdgeColumns.lean)
applied to $P_n X P_d$ gives the bounded column $X P_d$, with image in
the common smooth domain. Apply the same argument to the time generator
on that image twice. For $p^0\ge0$ and $\Re z,\Re w\ge0$,
[the scalar estimate](FieldMatch/EdgeRemainder.lean)

$$
|e^{-w p^0}-e^{-z p^0}+(w-z)p^0e^{-z p^0}|
\le 3|w-z|^2(p^0)^2
$$

then gives [norm differentiation](FieldMatch/EdgeDerivative.lean) up to
the boundary. These column bounds need only hold for each fixed smear.

[The right and left expressions](FieldMatch/EdgeOrder.lean) on
$\Re z\ge0$ and $\Re z\le0$, respectively, are

$$
P_d X e^{-zH}Y P_d,\qquad
e^{-zH}P_d Y e^{zH}X P_d e^{-zH}.
$$

The exterior exponentials in the second expression act only on the cut.
At $z=i s$ let $U(s)=e^{-i s H}$, the physical time translation in
[the matched convention](FieldMatch/EdgeAxis.lean). With a strictly
spacelike margin, [locality](FieldMatch/EdgeLocal.lean) gives

$$
[U(-s)XU(s),Y]=0
\quad\Longrightarrow\quad
XU(s)Y=U(s)YU(-s)XU(s).
$$

Thus the two values coincide for $|s|<2r$, for some $r>0$ fixed
before removing the smears. Their tangential derivatives agree there,
so [the two complex derivatives agree](FieldMatch/EdgePaste.lean).
This proves holomorphy of the joined product through the diameter.

## 3. Uniform removal of the smears

Suppose the two compressed field norms on every band $e>0$ are
bounded by $K(1+e)^k,L(1+e)^l$. For any integer $n\ge\max(d,1)$ and
$\Re z\ge0$, [telescoping successive cuts](FieldMatch/EdgeTelescope.lean)
gives

$$
(\Re z)^{k+l+2}
\| P_d X e^{-zH}Y P_d -
   P_d X P_n e^{-zH}P_n Y P_d\|
\le {2 K L\,3^{k+l}(k+l+2)!\over n}.
$$

For two approximants set $m=k+l+2$ and take their joined difference.
Choose $n$ first. At this fixed $n$ the single-field comparisons are
[norm continuous in the moving sites](FieldMatch/EdgeSites.lean).
On the left semicircle reverse the order and bound both exterior
operators by $e^{rd}$. For $|z|=r$ and real $|a|\le r$,

$$
|(z^2+r^2)^m|=(2r|\Re z|)^m,\qquad
|(a^2+r^2)^m|\ge r^{2m}.
$$

[Maximum modulus](FieldMatch/EdgeWeight.lean) therefore transfers the
[weighted circle estimate](FieldMatch/EdgeDisk.lean) to an unweighted
uniform Cauchy estimate on the real diameter. In particular at $a=0$
one obtains the cut of the smeared product. To let the height and the
two smears vary together, [freeze one sufficiently late smear](FieldMatch/EdgeLimits.lean)
and use its continuity at zero. At every fixed positive height both
the integer cutoff limit and the smear limit give
[the same product](FieldMatch/EdgeSpacelike.lean).

[Restoring the two exterior factors](FieldMatch/EdgeMixed.lean),
polarizing and using [the exact positions](FieldMatch/EdgeEquator.lean)
gives `edge_probe`. Nothing here interchanges the limit $t\to\infty$
with removal of the smears.

## 4. Consequence for the collision

[Compression](FieldMatch/EdgeNested.lean) from $e\ge d$ to $d$
commutes with both the positive-time product and its boundary value.
For each smooth vector and every $\eta>d$ the
[new interior alternative](FieldMatch/EdgeAction.lean) allows one fixed
$e\in[d,\eta)$ and a sequence of continuous tests converging pointwise
on operators to the diagonal evaluation at the $P_d$ projection of the
vector. For each test require the six interior derivative identities
of [the earlier argument](overlap_cone_fields_dec28.md#1-required-identities)
on its own subspace of rotated tests. The trace clause of that argument
now follows for every fixed $t$.

The two radial readings and the integrated segment give finite terms
on every sufficiently small positive band. Choose $\eta$ in that
interval. [The spatial remainder](FieldMatch/EdgeError.lean) follows
by finite-dimensional separation at $e$ and compression at $d$.
[trace_site](FieldMatch/TraceExpansion.lean) uses this option, and
[trace_probe](FieldMatch/TraceProbe.lean) supplies the trace from the
actual inputs of [gap_of_trace_fields](FieldMatch/TraceGap.lean).
No condition on the variation of the approximating tests with $t$
is needed because these tests are fixed before the separation limit.

## 5. Scope and checks

The [independent internal AI review](edge_review_dec28.md) includes
a varying-separation check and the role of strong graded locality.
I ran the [matching verifier](FieldMatch/verify_match.py) with
Lean 4.19.0 `6caaee842e94`, `-j1 --trust=0`, `--jobs 2` and `--union`
on the [rebuilt parent](overlap_reflected_fields_dec28.md#6-reproduction).
For standalone reproduction use the [full replay](overlap_angular_fields_dec28.md#reproduction).
I also repeated `--sources-only` after integrating `70f34ee4`.

| Stage | Modules | Reports | Inputs SHA-256 | Audit SHA-256 |
|---|---:|---:|---|---|
| Union | 1,267 | 6,219 | `9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0` | `45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf` |
| Matching | 251 | 802 | `e5fb3bffae055a3912ae2ba72ef8fdeacc967c161b835bc4d0e067225084ef1b` | `0f30a20f6043d81d7732d1ddb77761953118bed62849ea06bb4630a7a7645975` |

The 1,518 modules and 7,021 reports passed. Only `propext`,
`Classical.choice` and `Quot.sound` occur. The physical six-plane action,
the Wilson and radial inputs, the sector itself, the stress and
charge data and the magnetic comparison remain open. No unconditional
gap or grade change follows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
