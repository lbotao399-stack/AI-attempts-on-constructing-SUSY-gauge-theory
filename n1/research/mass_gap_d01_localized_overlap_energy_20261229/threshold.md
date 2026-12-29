# The action required by a concentrated chiral low mode

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use [Overlap (1)–(4)](overlap.md) and its conventions. The continuum
constant and spin calculation are from
[Benchmark §§1–3](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-actual-joint-Weyl-localized-sharp-continuum-action-benchmark-dec29.md).
The problem in its §5 was to transfer the constants to the actual
lattice spinor and action. Here we do so under a weighted local
condition. We assume no limiting smooth connection or convergence
of eigenfunctions.

## 1. Statement

At a positive face $p=(x,i,j)$, $i<j$, take the loop based at
$x$ following the positive $i$ then $j$ route and returning along
the other route. Write $U_p=\exp(\theta_p i\,n_p\cdot\sigma)$,
$0\le\theta_p<\pi$, $|n_p|=1$, with the zero angle understood.
Put $G_{ij}(x)=2r_p n_p$ in the basis $i\sigma_a/2$. Then
$$
 r_p=2\sin(\theta_p/2),\qquad E_p=1-\tfrac12{\rm Tr}\,U_p
       =r_p^2/2,\qquad |G_{ij}|^2=8 E_p .
$$
This choice makes the last relation exact. The linearization
of $\operatorname{Ad}(U_p)-1$ is $\operatorname{ad}(G_{ij})$
to error $O(r_p^2)$ uniformly on the collar. For a face set
$\mathcal P$, put $G_\mathcal P=G$ on those components and zero
on the rest. Take the Hodge projections **after** this restriction.
Use counting two-norm over sites, colors and $i<j$ without doubling
indices. Denote the duality acting on spin chirality $\sigma$ by
$\pi_\sigma$, so $\pi_++\pi_-=1$ as orthogonal projections.

**Theorem.** Let $w\ne0$ have one spin chirality, with support and
a fixed-width neighborhood in a nonwrapping lift. Take any sequence
with
$$
       \|Dw\|_2+\|R_\rho w\|_2=o(h),\qquad
       \sum_{p=(x,i,j)\notin\mathcal P} r_p |w(x)|^2=o(h^2).
                                                                    \tag{1}
$$
Here $h=\|w\|_4$ and $\rho$ is as in Overlap. Then
$$
 \boxed{\displaystyle
       \liminf\|\pi_\sigma G_\mathcal P\|_2^2\ \ge\
                           512\pi^2/81 .}                           \tag{2}
$$
Consequently $\liminf\sum_{\mathcal P} E_p\ge64\pi^2/81$.
For two such vectors of opposite chiralities with the same face
set the lower bound is $128\pi^2/81$. They need not have the same
height, profile, center or normalization. The estimates are uniform
for common upper bounds tending to zero in the ratios in (1).

## 2. A bilinear lattice Weitzenböck estimate

Put $e=\|\nabla w\|_2$, $u=e+h$. By Overlap (1), the symmetric
Dirac difference and forward second differences are $o(u)$ in
two-norm. Anti-Hermiticity and Clifford multiplication give
$$
 \begin{aligned}
 \|Aw\|_2^2
 &=\sum_i\|\delta_i w\|_2^2-
       \sum_{i<j}{\rm Re}\langle w,\gamma_i\gamma_j
                                     [\delta_i,\delta_j]w\rangle,\\
 \sum_i\|\delta_i w\|_2^2
 &=e^2-\tfrac14\sum_i\|\nabla_i^2w\|_2^2.
 \end{aligned}                                                       \tag{3}
$$
The second identity holds on the unit circle for each $T_i$.

For each $i<j$ expand the commutator into the four paths with
coefficients $st/4$, $s,t=\pm1$. In the term based at a corner
$y$ the two orders run to the opposite corner $z$. Their difference
is the oriented square minus identity at $y$, acting on $w(z)$
transported by the second order. Move $y$ to the lower corner $x$
by a boundary arc of that loop. The loop becomes the positive
$p$ or its inverse with orientation $st$, by cyclic change of
base and reversal. Its adjoint action minus identity is
$st\,\operatorname{ad}(G_{ij}(x))+O(r_p^2)$. The flat spin signs
multiply to one in the loop.

Both spinors transported to $x$ differ from $w(x)$ by sums of
boundedly many transported edge differences. Replace them one at
a time, bounding the other by its norm at its own corner. Each
resulting product with $r_p$ costs at most
$C\|R_\rho w\|_2 e$ after summing locations, by Cauchy.
The quadratic error at $x$ costs $C\|R_\rho w\|_2^2$.
All four terms now agree with coefficient $1/4$. Hence
$$
 e^2=\sum_x {\rm Re}\left\langle w(x),
        \sum_{i<j}\gamma_i\gamma_j\,\operatorname{ad}(G_{ij}(x))w(x)
                          \right\rangle+o(u^2).
$$
Discarding components off $\mathcal P$ costs $o(h^2)$ by (1).

Here is the spin normalization. In either Weyl space write
a two-form of the active duality as $\sum_j\eta^j B_j$ with
orthogonal self-dual or anti-self-dual symbols of squared norm
two. The Clifford products on that space use those symbols times
$i\sigma_j$ up to choice of axes and overall sign. With $J_a$
the Hermitian spin-one generators this leaves
$2\sum B_{ja}\sigma_j\otimes J_a$ up to sign. For a unit spinor
in Schmidt form $\sqrt p\,|\uparrow\rangle v+
\sqrt{1-p}\,|\downarrow\rangle z$ with orthonormal complex color
vectors, set $M_{ja}=\langle\sigma_j\otimes J_a\rangle$.
The cross product calculation of Benchmark §1 gives
$$
 |M|^2=1+2p(1-p)-p^2|v^Tv|^2-(1-p)^2|z^Tz|^2
                          -2p(1-p)|v^Tz|^2\le 3/2.
$$
Indeed the diagonal spin row has squared norm
$p^2(1-|v^Tv|^2)+(1-p)^2(1-|z^Tz|^2)+2p(1-p)|v^Tz|^2$.
The other two together give $4p(1-p)(1-|v^Tz|^2)$.
Since $2|B|^2=|\pi_\sigma G_\mathcal P|^2$, this yields
$$
                  e^2\le\sqrt3\|\pi_\sigma G_\mathcal P\|_2 h^2
                                     +o((e+h)^2).                   \tag{4}
$$
To prove (2) take any subsequence with bounded projected curvature
norm. Then (4) implies $e=O(h)$ and the errors $o(u)$ above are
$o(h)$.

## 3. Recovering the sharp scalar inequality on the lattice

Work on the lift extended by zero. On each unit cube with lower
corner $x$, transport the 16 spinor values to $x$ by coordinate-ordered
edge paths. Let $v_x$ be their multilinear interpolation there.
Write $v$ for this piecewise spinor and $g=|v|$ for its length.
First take interior gradients on open cubes.

* In $L^2$ over all cubes, $\partial_i v_x=\nabla_i w(x)+o(h)$,
  with the error referring to the norm of the whole array.
  Reorder each interpolated edge to a path to its initial corner
  followed by an $i$ step. The finitely many reorderings on $w$
  cost $C\|R_\rho w\|_2$. Transporting that edge difference back to
  compare with $\nabla_i w(x)$ telescopes $\nabla_j\nabla_i w$
  along the path to its initial corner. Their two-norms are $o(h)$.
  The interpolation weights are nonnegative with sum one.
* The symmetric and forward differences differ by a shifted
  second difference divided by two. Thus the interior gradient
  has norm at most $e+o(h)$ and the interior Clifford derivative
  has norm $o(h)$.
* On a common face align the two base frames by the intervening
  link. The two representations at a shared vertex differ by a
  bounded number of square swaps. By convex interpolation and the
  reverse triangle inequality for lengths, the sum of squared
  $L^2$ norms of the jumps of $g$ over all faces is bounded by
  $C\|R_\rho w\|_2^2=o(h^2)$.

For a four-tuple of spinors $b$ write $Cb=\sum\gamma_i b_i$.
Then $CC^*=4$. The projection onto $\ker C$ is $1-C^*C/4$.
On $n\otimes v_0$ with $n$ a real unit direction and $v_0$ a unit
spinor, the projected norm is $\sqrt3/2$ by the Clifford relations.
Pair with the gradient in the direction of the length gradient
and $v_0=v/|v|$, bounding the complementary piece by $|Cb|/2$.
This gives
$$
     \|\nabla_{\rm int}g\|_{L^2}\le(\sqrt3/2)e+o(h).                \tag{5}
$$
The derivative of the length vanishes almost everywhere on its
zero set, so this also handles zeros.

Smooth $g$ by a fixed smooth nonnegative probability kernel
$\varphi$ supported in the unit ball of $\mathbb R^4$.
In the distributional gradient the additional face measures are
the jumps times unit normals. Convolution of these measures has
$L^2$ norm bounded by a constant times their square-summed face norm.
Indeed each point sees boundedly many faces, each integral is bounded
by Cauchy and each face has a bounded-volume neighborhood. The
interior term costs at most its norm by Young's inequality. Thus
(5) holds for the full gradient of $\varphi*g$.

We verify that smoothing retains the four-norm to first order.
For a compactly supported covariant array $f$ on the lift,
$\|f\|_4\le C\|\nabla f\|_2$. To see this, interpolate the
nonnegative vertex lengths by multilinear polynomials. Their
fourth integral dominates a constant times the discrete fourth
sum by positivity of the corner weights. The two-norm of their
gradient is bounded by $C\|\nabla f\|_2$ by the ordinary edge
inequality. Apply the continuum Sobolev inequality.
Use this rough bound on $f=\nabla_i w$ to get
$\|\nabla_i w\|_4=o(h)$. Compare $g$ with the piecewise constant
function $g_0$ equal to $|w(x)|$ on cube $x$. Every transported
vertex differs in length from this value by at most a sum of
boundedly many edge norms. Hence $\|g-g_0\|_{L^4}=o(h)$. The
same edge argument gives $\|g_0(\cdot-z)-g_0\|_{L^4}=o(h)$
uniformly for $|z|\le1$. Thus $\|\varphi*g\|_{L^4}=h+o(h)$.

Apply the sharp four-dimensional Sobolev inequality
(Aubin–Talenti, in the units of Benchmark §2) to $\varphi*g$.
Its constant is $8\pi/\sqrt6$, as can also be checked on
$(1+|x|^2)^{-1}$ by truncation. We obtain
$$
        \frac{8\pi}{\sqrt6}h^2\le \tfrac34 e^2+o(h^2).
$$
Combine with (4) and square. This gives
$(8\pi/\sqrt6)^2\cdot16/27=512\pi^2/81$, proving (2).
The doubling for opposite chiralities uses orthogonality on
the common restricted chord array.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
