# Curvature carried by small singular values in the original overlap vacuum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and D01 at E13.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [target](overlap_current_products_target_dec23.md).
All estimates in this note hold for the actual gauge law
$\mathbb P_m$ at **every** $0\le m\le1$, including the massless
denominator. $D$ always denotes the massless half overlap.

## 1. Projection on the full fine lattice

Let $\Pi_t=\mathbf1_{\{|D|\le t\}}$ with $|D|=(D^\dagger D)^{1/2}$,
including zero modes. Use $\ell=1+\log\beta$ and
$t_0=(\ell/\beta)^{1/4}$. For an increasing plane $p$ and a
smooth spinor $f$ supported in a fixed physical box, take the
spin-color column
$$
                       v(x)=a^2 f(ax)\otimes F_p(x)/g .
$$
The color column is in the original orthonormal frame. This is
the row in the quadratic form obtained by testing the **raw**
pair with $a^3$ in front. The current itself has its original
$a^{1/2}/g$ weight. Write $\|\cdot\|_2$ for the counting norm
with the given site metrics. For fixed $1\le r<\infty$,
uniformly in $t_0\le t\le1$,
$$
 \boxed{\displaystyle
 \left\|\ \|\Pi_t v\|_2\ \right\|_{L^r(\mathbb P_m)}
             \le C_r\,t(1+|\log t|)\|f\|_{C^1}.}                   \tag{1}
$$
For $t<t_0$ one may retain the bound at $t_0$. The same estimate
holds for fixed linear combinations of such columns with the
spin matrices of the currents. Rank control alone would not
give (1) for a column built out of the same gauge links.

## 2. Local squared and fourth powers of rectangle chords

Use [rectangle moments (1)](overlap_rectangle_moments_dec13.md),
blob **f4fdf8bd73c92870a4a1088abc7c4c8304ed86d8**.
Write $V=N^4$, $\sigma=\beta^{-1-1/440}$ and let $U_h(x)$ be the
oriented square of side $h$ in plane $p$ based at its lower corner.
Use the unit quaternion chord $|1-U_h|$. For dyadic
$1\le h\le 2/t_0$ put $X_h=\beta |1-U_h|^2/h^2$.
These squares lie within the range of that theorem. Outside a common
event of probability at most $e^{-V\sigma}$, one has
$$
 V^{-1}\sum_{x\ {\rm sites}} X_h(x)\mathbf1_{\{X_h(x)\ge u\}}
                       \le C(e^{-cu}+h^2\sigma)\quad (u\ge0).       \tag{2}
$$
The event of validity can be chosen invariant by translations
by imposing precisely these averaged inequalities. Temporal spin
seams at translated positions are related by a sign conjugation.

For the sites $\mathcal B$ of any fixed enlarged physical box,
both
$$
                a^4\sum_{x\in\mathcal B\ {\rm sites}} X_h(x),
       \qquad   a^4\sum_{x\in\mathcal B\ {\rm sites}} X_h(x)^2       \tag{3}
$$
are bounded in every fixed $L^r(\mathbb P_m)$, independently of
$h$. Indeed cut at $u=B\ell$ with $B$ large enough that
$e^{-cu}\le\beta^{-4}$. Below this cut use translation invariance
and (2). The expectation at one site of
$X_h^j\mathbf1_{\{X_h\le B\ell\}}$ for any fixed $j\ge1$ on
the event is at most $C_j(1+h^2\sigma(B\ell)^j)$ by integrating
the tail beyond one. This is bounded since $h^2\le4/t_0^2$.
Apply the triangle inequality in $L^r$ to the truncated sums.
Above the cut, $X_h\le4\beta/h^2$ gives bounds on the event
for the two sums respectively of
$$
         C d^4(\beta^{-4}+h^2\sigma),\qquad
         C d^4(\beta^{-4}+h^2\sigma)\beta/h^2 .
$$
Here $d=aN$ is the physical side of the target,
$d^4\beta\sigma\to0$. On failure the deterministic bound by
$4\beta$ per $X_h$ is enough. In particular $\|v\|_2$ is bounded
in every fixed moment for $\|f\|_\infty\le1$, including the four
shifted leaves.

## 3. A gradient estimate away from a small set

Write $L$ for the sum of the four covariant Wilson Laplacian
increments, and $\nabla$ for the list of forward differences
with the thermal shifts, so $\|\nabla z\|_2^2=2(z,Lz)$.
Use [the local November form (3)](plaquette_low_mode_count.md),
blob **eabdc56e95619b72c8ac73711bea90fe9a2a365f**,
$$
              L\le14D^\dagger D+W .
$$
Here $W(x)$ is thirty times the maximum nearby adjoint face
chord specified there. The polar identity used in this estimate
is for the same $D$ and the same signed shifts. By the elementary
case of (2) and bounded incidence, on the event of validity
$$
 W\le C\sqrt{\ell/\beta}+W_{\rm bad},\qquad
             \sum_{x\ {\rm sites}} W_{\rm bad}(x)^2
                              \le C V\sigma/\beta .                 \tag{4}
$$
For example retain in the maximum defining $W_{\rm bad}$ only
the faces with $X_1\ge B\ell$. The adjoint chord is at most twice
the fundamental one.

Partition the torus into rectangular boxes of side lengths
between $R=\lceil1/t_0\rceil$ and $2R$. For a fixed small $\eta>0$
mark the boxes with $\sum_{x\in B'\ {\rm sites}}W_{\rm bad}(x)^2
>\eta^2$, where $B'$ denotes a box. Use a real site cutoff $\chi$
equal to the graph distance from the marked union divided by
$R$ and capped at one, identically one for an empty union.
Its exceptional set has at most $C_\eta V R^4\sigma/\beta$
sites by (4) and the volume of a one-box enlargement. Hence
$$
          \|(1-\chi)v\|_2^2
                   \le C_\eta d^4(\ell R^4\sigma/\beta+\sigma)
                                \|f\|_\infty^2
                   \le C_\eta d^4\sigma\|f\|_\infty^2 .             \tag{5}
$$
Indeed the clover square divided by $g^2$ is bounded by a fixed
sum of $X_1$ at its leaves. Use $B\ell$ on the truncated part
and (2) for the other part, including the fixed offsets.
The deterministic truncation and the event estimate have
different roles here.

For $\psi$ in the range of $\Pi_t$ put $z=\chi\psi$.
On any unmarked box $B'$ the four-dimensional Sobolev bound
gives
$$
 \sum_{x\in B'\ {\rm sites}} W_{\rm bad}(x)|z(x)|^2
    \le\eta\|z\|_{4,B'}^2
    \le C\eta\big(\|\nabla z\|_{2,B'}^2+R^{-2}\|z\|_{2,B'}^2\big).
$$
Only internal edges are used. Apply the scalar inequality to
$|z|$, whose differences are bounded by the covariant differences
even at a seam. For completeness, multilinear interpolation on
unit cubes controls the fourth power sum from above by a constant
times the integrated fourth power, by equivalence of the norms
on the finite vertex data. Its integrated squared gradient is
bounded by the summed squared edge differences and its squared
integral norm by the squared counting norm. Rescale the ordinary
four-dimensional Sobolev inequality on the rectangle of bounded
aspect ratio to obtain the displayed bound. On marked boxes $z=0$.
Choose $\eta$ to absorb the gradient term into $2(z,Lz)$.

By [kernel locality (1)](overlap_edge_segments_dec23.md) at zero
derivative order, the commutator $[D,\chi]$ has norm at most $C/R$.
Indeed its row and column sums are bounded by the first absolute
distance moment of the exponentially local kernel times $1/R$.
This input concerns $D$ itself and does not require a mass bound.
Consequently $\|Dz\|_2\le(t+C/R)\|\psi\|_2$ and
$$
             \|\nabla(\chi\psi)\|_2\le C t\|\psi\|_2
                     \qquad(t\ge t_0).                            \tag{6}
$$
This applies to a spectral column chosen after observing the
field. There is no global pointwise small-plaquette hypothesis
of order $t^2$.

## 4. Summation by parts on dyadic squares

Define the color vector $Y_h(x)$ by taking the original
Lie-algebra components of $(U_h-U_h^{-1})/(2g h^2)$.
The field $F_p/g$ is the mean of four such $Y_1$ based at
the respective lower corners and transported to the central
site by the leaf paths. Let $z$ be any spin-color column.
Set $f_x=f(ax)$ and consider
$$
              B_h=a^2\sum_{x\ {\rm sites}}
                    ( f_x\otimes Y_h(x),z(x)).
$$
The inner product is Hermitian, with the first argument
antilinear. By (3) the random factor
$A_h=h(a^4\sum_{x\in\mathcal B\ {\rm sites}} |Y_h(x)|^2)^{1/2}$
has uniformly bounded $L^r$ norms. Use a single enlarged box
throughout, since $a/t_0\to0$.

For the four subsquares with offsets
$e\in\{0,h\hat\rho,h\hat\sigma,h(\hat\rho+\hat\sigma)\}$
in a square of side $2h$, let $T_e$ transport their lower
corners back along the tree going first in $\sigma$ and
then in $\rho$. One has
$$
 Y_{2h}(x)=\tfrac14\sum_{e\ {\rm offsets}}T_eY_h(x+e)+E_h(x),
 \qquad
 |E_h(x)|\le \frac{C}{g h^2}
         \sum_{e\ {\rm offsets}}|1-U_h(x+e)|^2 .                    \tag{7}
$$
To check the order, gauge the six horizontal coarse bonds and
the two left vertical bonds of the three-by-three vertex grid
to one. If the vertical links on the other columns are $V_{ij}$
with $i=1,2$ and rows $j=0,1$, the small holonomies in each
row are $V_{1j}$ and $V_{2j}V_{1j}^{-1}$. Multiply right then
left on the bottom, then right then left on the top. The product
is $V_{20}V_{21}$, the large holonomy. Undoing the gauge gives
the transports of (7). Expand the product of four unitaries
around one and take its anti-Hermitian part. Products of two
or more differences cost the sum of their squared chords,
since every chord is at most two. The factor $1/4$ comes from
the fourfold area. This proves (7) without commuting the links.
By (3),
$$
      \left(a^4\sum_{x\in\mathcal B\ {\rm sites}}|E_h(x)|^2
             \right)^{1/2}=\beta^{-1/2} B'_h,\qquad
                    \|B'_h\|_{L^r(\mathbb P_m)}\le C_r .
$$
Indeed the error at a site is bounded by $C\beta^{-1/2}$
times the sum of four $X_h$.

For $\|f\|_{C^1}\le1$, translate each of the four terms of
(7) in the site sum. The change in $f$ is bounded by $2ah$.
The counting two-norm of the change of $z$ after covariant
translation is at most $2h\|\nabla z\|_2$, by telescoping along
the path and applying unitarity at each step. Thus
$$
 |B_h-B_{2h}|\le
 C A_h(\|\nabla z\|_2+a\|z\|_2)+C\beta^{-1/2} B'_h\|z\|_2 .          \tag{8}
$$
The initial difference between $(v,z)$ and $B_1$ satisfies
the same estimate without $B'_1$, by the bounded leaf paths.
All sums involving $f$ stay off the seam on the lift.

Take $\psi=\Pi_t v$ and $z=\chi\psi$ in (8). Stop at the
largest dyadic $h\le1/t$, where $|B_h|\le2t A_h\|\psi\|_2$.
By (5), (6), $\beta^{-1/2}\le t$ and $d^2\sqrt\sigma\le t_0$,
$$
 \|\psi\|_2^2= (v,\psi)
  \le C t\left(1+\sum_{\substack{1\le h\le1/t\\{\rm dyadic\ sides}}}
                   (A_h+B'_h)\right)\|\psi\|_2 .
$$
Divide when nonzero and take the moment norm by the triangle
inequality. On failure use $\|\psi\|_2\le C\sqrt\beta$ and its
exponentially small probability. This proves (1). No projection
has been discarded from the physical denominator or the definition
of a current.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
