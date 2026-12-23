# A small curvature estimate on three- and four-dimensional boxes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Input, target and conventions](overlap_collar_energy_target_dec23.md).

## 1. Free boundaries

Take a rectangular grid of dimension $n=3$ or $4$, with integer
side lengths in $[L,2L]$, $L\ge1$. Use its vertices, edges and
unit squares including those on its boundary. Count each cell in its
positive orientation once. For a real cochain $d$ denotes the oriented
coboundary and $d^*$ its adjoint in counting measure. Extend componentwise
to imaginary quaternions with Euclidean scalar product. Write $\|\cdot\|_p$
for the counting $\ell^p$ norm and put
$$
                 q=\frac{2n}{n-2},\qquad h=L^{(4-n)/2}.
$$
The two estimates used here are
$$
 \|\phi\|_q\le C\|d\phi\|_2
       \quad(\phi\text{ a site field of mean zero}),\qquad
 \|A\|_q\le C\|dA\|_2
       \quad(A\text{ an edge field with }d^*A=0).                 \tag{1}
$$

For details, on an interval with $l$ links the difference takes $l+1$
sites to $l$ edges. Its adjoint on edges inserts a zero at each missing
end before taking the signed difference. In the tensor product box the
edge Laplacian $dd^*+d^*d$ is diagonal in the edge direction. The mixed
terms cancel because differences in distinct factors commute, with
opposite incidence signs. For the component in direction $i$ there is
the interval difference times its adjoint in that direction and the
adjoint times difference in the others. Thus its quadratic form counts
all squared neighboring differences and both end squares in direction
$i$. The constant mode is absent. Summing differences on coordinate
lines and applying Cauchy–Schwarz gives
$\|A\|_2\le CL(\|dA\|_2+\|d^*A\|_2)$, and the mean-zero version for
sites follows by subtracting coordinate averages successively.

On each such array the Sobolev bound by
$C(\|\mathrm{differences}\|_2+L^{-1}\|\mathrm{array}\|_2)$ follows
by even reflection out to distance $L$, cutoff of slope $C/L$ and
piecewise multilinear interpolation on unit cubes. These operations
duplicate entries a bounded number of times. On a unit cube the
interpolated $L^q$ norm is equivalent to the nodal $\ell^q$ norm by
finite dimensionality, and the squared gradient integral is bounded by
the sum of squared edge differences. Apply the Euclidean Sobolev
inequality $\|u\|_{2n/(n-2)}\le C_n\|\nabla u\|_2$ for compactly
supported $H^1$ functions. This proves (1), including the end terms.
Bounded side lengths can also be handled by finite dimensionality.
The same interpolation in dimension three gives the following local
oscillation bound on a cube of side $L$:
$$
            \max_{x,y}|\phi(x)-\phi(y)|
                     \le C L^{1/2}\|d\phi\|_6 .                    \tag{2}
$$
Indeed scale to the unit cube and use the $W^{1,6}$ Morrey inequality,
subtracting the mean. For instance on each ball the difference from
the average is bounded by integrating the gradient on radial lines
with kernel $C|x-y|^{-2}$, whose $6/5$ norm is $C L^{1/2}$.
The same argument uses convex cubes by averaging the segments to
their points.

## 2. Continuing the gauge condition

Write $g_x U_{xy}g_y^{-1}$ for the transformed link and use
$A_{xy}=\log(g_x U_{xy}g_y^{-1})$ in the small angular chart,
so $|A_{xy}|$ is exactly the fundamental angle. Put
$F^2=\sum_{f\ {\rm squares}}E_f$. There are absolute $\delta,C>0$
such that
$$
 h F\le\delta
 \quad\Longrightarrow\quad
       \exists\,g\quad d^*A=0,\qquad \|A\|_q\le C F .              \tag{3}
$$
The chart condition is part of the conclusion. Nothing is fixed on the
boundary. The same assertion holds with any fixed bound on aspect
ratios, with constants depending on that bound.

For links in a fixed small chart, expand the four exponentials in
their given order. The linear term is $dA$ and the remaining
quaternion has norm at most $C$ times the sum of the four squared
angles. Since the face chord squared is $2 E_f$, finite incidence
and Hölder give
$$
             \|dA\|_2\le C(F+\|A\|_4^2)
                         \le C(F+h\|A\|_q^2).                     \tag{4}
$$
Also $\|A\|_n\le C h\|A\|_q$. At any such field with $h\|A\|_q$
small, the differential of $d^*A$ under site rotations, restricted to
mean-zero generators, is invertible onto mean-zero values. In fact the
edge derivative on left site multiplication by $\exp(t\phi)$ is
$-d\phi$ plus an error bounded by
$C|A_{xy}|(|\phi(x)|+|\phi(y)|)$ by the smooth logarithm.
Pair the divergence of this error with $\phi$. Its absolute value is
at most
$$
       C\|d\phi\|_2\|A\|_n\|\phi\|_q
                        \le C h\|A\|_q\|d\phi\|_2^2 .
$$
The principal term is $-\|d\phi\|_2^2$. This proves injectivity and
both dimensions are three times the number of sites minus three.

Suppose initially $\|A(0)\|_q\le K F$ for a fixed $K$.
Solve by site rotations for
$d^*A(t)=(1-t)d^*A(0)$, $0\le t\le1$. For instance integrate the
smooth differential equation obtained by applying the inverse just
proved to $-d^*A(0)$ at each time. Along this solution apply (1) to
$A(t)-(1-t)A(0)$, then (4):
$$
 \|A(t)\|_q\le K F+
          C_0\{2F+h\|A(t)\|_q^2+h K^2 F^2\}.                      \tag{5}
$$
Take $C_0\ge1$ also sufficient for (1) combined with (4).
For $hF$ sufficiently small in terms of $K,C_0$, (5) excludes a first
crossing of $2(K+2C_0)F$ when $F>0$. This bound stays in the chart
and in the invertibility region. Compactness of the finite product of
site groups gives continuation through time one. At time one apply
(1) directly to $A(1)$, use (4) and absorb the quadratic term:
$\|A(1)\|_q\le2C_0 F$. This last constant is independent of $K$.
If $F=0$, transportation from one vertex is path independent by
elementary square moves in the box, giving identity links.

## 3. Initialization without a loss per layer

Induct on the sum of side lengths. On the unit box use an axial tree.
Every remaining link closes a loop tiled by a bounded number of
squares, so its angle is bounded by $C F$ by bi-invariance. If a side
exceeds one, remove the final layer in a longest direction. The shrunken
box still has aspect ratio at most two. Its minimum side and curvature
sum have not increased. Apply (3) there with constant $2C_0$.
Extend the gauge by setting all normal links to the added layer
equal to one. Each new tangential link differs from the old one
directly underneath by the chord of its intervening face. The angular
triangle inequality and $\ell^q\le\ell^2$ on counting measure give
$$
                  \|A(0)\|_q\le(4C_0+C) F .
$$
Here the angular distance of a group element from identity is at most
$\pi/2$ times its chord. Choose $K$ once to cover both initializations
and $\delta$ once as in §2. The improvement at time one restores
$2C_0$ at every step. For a larger fixed aspect bound at least two
the longest-side deletion preserves that bound as well. This proves
(3) with no logarithm of the box size.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
