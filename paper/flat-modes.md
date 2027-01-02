# Why a small plaquette does not control a gluino denominator

[The two grids](retained.md) · [Ordered coefficients](sources.md) · [Large plaquettes](conditional.md) · [Positive comparison](chiral-weights.md)

The smooth gauge weight can be positive when the gluino vacuum
coefficient vanishes. In this example **four physical bilinears** give
a nonzero numerator there. Even if one drops the zero set and marks a
specified large fine plaquette, the ratio is unbounded on sets of
positive measure at fixed volume. The final division in the
[definition of expectation](../formal/overlay/Paper/Target.lean) is
after integration.

## A flat field on both grids

Keep the same cut as in the hopping operator. On the side $N$ let every
link crossing its cut be $\mathrm i\sigma_3$ and every other link be
one. Call this retained field $V_0$. Parallel edges of a plaquette have
the same value and all values commute. Every plaquette is one.
For the side $2N$ put the cuts at twice the old coordinates plus one.
Only the first edge of a retained path can cross these new cuts. The
two-link products give $V_0$, all fine plaquettes are one and
$W_{\rm eff}(V_0)>0$ by the [positive lift criterion](retained.md#which-weight-is-left).

In the Pauli basis, conjugation by $\mathrm i\sigma_3$ is
$\operatorname{diag}(-1,-1,1)$. Including the antiperiodic sign gives
$\operatorname{diag}(1,1,-1)$ on each cut. The four signed translations
commute. On a common eigenvector with phases $e^{\mathrm i p_\mu}$ set
$b=-1+\sum_{\substack{0\le\mu\le3\\\text{axes}}}(1-\cos p_\mu)$
as in the [free symbol](large-fields.md#free-pfaffian-without-a-volume-dependent-minimum-eigenvalue).
Its Wilson modulus and overlap operator satisfy

$$
\begin{aligned}
 R(p)^2&=b^2+\sum_{\substack{0\le\mu\le3\\\text{axes}}}\sin^2p_\mu
 \ \ge 1,\\
 D(p)&=\frac12\left(1+\frac{b+\mathrm i\,\gamma^\mu\sin p_\mu}{R(p)}\right),
 &D(p)^\dagger D(p)&=\frac{R(p)+b}{2R(p)}\,1 .
\end{aligned}
$$

A zero requires all sines zero and $b<0$. Any phase $-1$ gives $b\ge1$.
Thus all translations fix a zero mode. Conversely, on their common
fixed space the Wilson operator is $-1$ and $D=0$. Going once around
one direction kills the last color of a fixed vector. The other two
colors are constant. The dimension is $4\cdot2=8$, also at $N=1$.
[FlatMode](../formal/overlay/Paper/FlatMode.lean) checks the lift and
the signs. [FlatTransport](../formal/overlay/Paper/FlatTransport.lean)
and [FlatKernel](../formal/overlay/Paper/FlatKernel.lean) give a second
proof using the covariant difference estimate at zero curvature.

A [bound on the fraction of small singular values](low-modes.md)
allows this example. Eight zeros contribute $8/(12N^4)$ to that
fraction while making any inverse of $D$ impossible.

## Which insertion survives?

Put $A=C D(V_0)$, the skew matrix in the positive Berezin exponent.
Let $L$ have the eight constant spin and color vectors for its columns,
with nonzero entries one. Read out those eight components at one site
$x$ by the matrix $R$ in the following calculation. Thus $R L=1_8$
and $A L=0$. The [change of variables](../formal/overlay/Paper/NullScaling.lean)
with matrix $1+(z-1)LR$ gives

$$
\begin{aligned}
 [1+(z-1)LR]^T A [1+(z-1)LR]&=A,\\
 \det[1+(z-1)LR]&=\det[1_8+(z-1)RL]=z^8,\\
 \operatorname{Berezin}\left(e^{\lambda^T A\lambda/2}
 X(\lambda+(z-1)LR\lambda)\right)
 &=z^8\operatorname{Berezin}\left(e^{\lambda^T A\lambda/2}X(\lambda)\right).
\end{aligned}
$$

A product of fewer than four target fields has degree at most six,
even after mixing. Its integral vanishes by comparing degrees in $z$.
For four fields take the coefficient of $z^8$. Only the quadratic
parts restricted to the constant modes survive. In particular each
curvature–gluino field and each scalar subtraction gives zero in this
coefficient.

Write $\lambda_{s,j}(x)$ for the generator with spin $s$ and adjoint
color $j$, both numbered from zero. The surviving parts of the left
and right bilinears at **any** insertion site are respectively

$$
 2\sum_{\substack{j=0,1\\\text{transverse colors}}}
   \lambda_{0,j}(x)\lambda_{1,j}(x),\qquad
 -2\sum_{\substack{j=0,1\\\text{transverse colors}}}
   \lambda_{2,j}(x)\lambda_{3,j}(x).
$$

Within each sum the two terms commute and square to zero.
For $X$ the product of two left followed by two right bilinears,
with the target subtraction of six in each, the coefficient is
$2^2(-2)^2\cdot2!\,2!=64$ times the word at $x$ in order

$$
 (0,0),(1,0),(0,1),(1,1),(2,0),(3,0),(2,1),(3,1).
$$

The form restricted to $\ker R$ is nonsingular. A vector there pairing
to zero with $\ker R$ also pairs to zero with $\operatorname{im}L$
and hence with the entire space. It belongs to
$\ker A=\operatorname{im}L$ and is zero. Consequently the complementary
Pfaffian of this word is nonzero. The sites can coincide in this
calculation. See [SiteModes](../formal/overlay/Paper/SiteModes.lean),
[Saturate](../formal/overlay/Paper/Saturate.lean),
[NullPair](../formal/overlay/Paper/NullPair.lean) and
[FlatTest](../formal/overlay/Paper/FlatTest.lean).

## A large fine plaquette with all retained plaquettes flat

Fix an odd root $2x+\mathbf 1$ and distinct directions $i,j$. A retained
path in direction $j$ uses edges based at all-odd sites or at sites
whose only even coordinate is $j$. The edge in direction $j$ based at
$2x+\mathbf 1+\hat i$ is unused. Multiply that link of the flat lift
on the left by $g\in\mathrm{SU}(2)$. Every changed plaquette is conjugate
to $g$ or $g^{-1}$, so its radius is $\|1-g\|$. This includes the chosen
$i,j$ plaquette at the root. No link occurs twice in one of these
squares, even on side two. Other squares stay flat.
[FreeEdge](../formal/overlay/Paper/FreeEdge.lean) checks these claims.

Suppose $c(g)>0$ for the cutoff $c$ and $0\le\delta<\|1-g\|$.
The trace is $2-\|1-g\|^2$, so every fine weight factor is positive.
Let $H$ be the indicator of radius at least $\delta$ at the chosen
square $p$. On the support of the cutoff,

$$
 0\le\max(0,\|1-U_p\|-\delta)\le H(U).
$$

The lower function is continuous and positive at the disturbed lift.
Its integral with the fine weight at fixed $V$ is continuous and
positive near $V_0$. This proves a strict lower bound there for the
corresponding integral with $H$. Since $X$ is independent of the fine
links, [the source $A_{HX}(V)$](retained.md#keep-the-source-inside-the-fibre-integral)
equals that indicator integral times $X$.

## Failure on a set of positive Haar measure

Replace every crossing by $e^{\mathrm i\theta\sigma_3}$. In the two
transverse colors the adjoint eigenvalues are $e^{\pm2\mathrm i\theta}$.
Thus

$$
 \det(1+\operatorname{Ad}(e^{\mathrm i\theta\sigma_3}))
 =2(1+e^{2\mathrm i\theta})(1+e^{-2\mathrm i\theta})
 =8\cos^2\theta .
$$

At $\theta=\pi/2-t$, $0<t<\pi$, there is no signed parallel vector.
These nonsingular flat fields approach $V_0$.
[Holonomy](../formal/overlay/Paper/Holonomy.lean) and
[FlatPath](../formal/overlay/Paper/FlatPath.lean) verify this path.

At each positive fibre the gap of the Hermitian Wilson matrix makes
the [overlap and every fixed unnormalized coefficient continuous](../formal/overlay/Paper/SourceContinuity.lean).
For every finite $C_0$ and every neighborhood of $V_0$, a subset of
**positive retained Haar measure** within that neighborhood satisfies

$$
\begin{gathered}
 W_{\rm eff}(V)>0,\qquad
 \operatorname{Berezin}(e^{\lambda^T CD(V)\lambda/2})\ne0,\\
 C_0 W_{\rm eff}(V)
 \left|\operatorname{Berezin}(e^{\lambda^T CD(V)\lambda/2})\right|
 <
 \left|\operatorname{Berezin}
   (e^{\lambda^T CD(V)\lambda/2}A_{HX}(V))\right|.
\end{gathered}
$$

Indeed the strict inequality holds at $V_0$ already with the continuous
lower function. It persists on a neighborhood. Pick a nonsingular
point on the path inside it and shrink around that point to retain a
nonzero vacuum. Nonempty open sets have positive product Haar measure.
This argument also allows any prescribed positive upper bound on all
retained plaquette radii. See [Unbounded](../formal/overlay/Paper/Unbounded.lean),
[MarkIntegral](../formal/overlay/Paper/MarkIntegral.lean) and
[MarkedTest](../formal/overlay/Paper/MarkedTest.lean).

The estimate excluded here divides by a background vacuum. The
[conditional gauge estimate](conditional.md) divides by $W_{\rm eff}$
alone. Step 9 needs control after integrating the interacting fields.

## Rate on the flat family

The following Fourier calculation gives the rate, beyond the
positive-measure assertion proved above. Allow the angle in each
direction to be $\pi/2-t_\mu$. Write $|t|$ for the Euclidean length
of this four-vector. Only the two transverse momenta $p=\pm2t/N$
approach zero. Write $\lambda(p)$ here for the singular value of
$D(p)$. Rationalizing the free symbol gives

$$
 \lambda(p)^2=\frac{\sum_{\substack{0\le\mu\le3\\\text{axes}}}
 \sin^2 p_\mu}{2R(p)(R(p)-b)},\qquad
 \lim_{t\to0}\frac{\lambda(2t/N)^2}{|t|^2}=\frac1{N^2}.
$$

The denominator tends to four and the numerator divided by $|t|^2$
tends to $4/N^2$. The eight soft singular values contribute
$\lambda(2t/N)^4$ to the absolute Pfaffian. All others give a
continuous factor with nonzero limit. In an orthonormal kernel basis
each constant mode has value $1/N^2$ in its chosen component.
The restriction of the ordered eight-generator word has determinant
$N^{-16}$. In this basis the Pfaffian on the complement gives precisely
the same limiting hard factor, since $C$ is unitary and changes of
orthonormal basis have determinant of modulus one. Hence

$$
 \lim_{t\to0}|t|^4
 \left|\frac{\operatorname{Berezin}(e^{\lambda^T CD(V)\lambda/2}X)}
 {\operatorname{Berezin}(e^{\lambda^T CD(V)\lambda/2})}\right|
 =64\,N^{-16}N^4=\frac{64}{N^{12}} .
$$

For a common scalar displacement $t_\mu=t$ the multiplier $t^4$ gives
$4/N^{12}$. This calculation concerns the four flat angles only.
It does not determine integrability in the full Haar measure.
