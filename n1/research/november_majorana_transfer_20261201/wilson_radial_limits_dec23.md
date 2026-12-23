# The four-space law at general angles and the order of Wilson limits

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D01, D04, D06 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep [the original thermal family](wilson_radial_target_dec23.md),
[the signed estimates](wilson_radial_series_dec23.md) and
[the smooth split](wilson_radial_spectrum_dec23.md)
through **126797794ef9306cc0da24659de6269269c94646**.

## 1. A common hierarchy on all finite graphs

Take the joint limit of the target with any allowed masses.
Sites carry physical positions $X$ in a fixed compact set.
Use a deterministic finite family of anchors $Y_i$ and the
paths of [geometry §§1–2](wilson_radial_geometry_dec23.md),
including any fixed finite polygonal gauge observations.
For the field-ordered list of $k$ equations and $l$ ordinary
tags use arbitrary smooth compact joint tests of the $k+l$
position arguments and any fixed components. Gauge singlets
are obtained by the original color contractions at common
anchors or along the graph. Open indices below are components
of the generating functional before that contraction.

The gauge products on distinct elementary segments converge
jointly to independent normalized Haar variables. Use a single
variable at every repeated reading and an inverse at every
reversal. Write $dW$ for this product law. For separate rows
$f_i$ in position, spin and color, the limiting measure on
these variables is zero for $k\ne l$, and for $k=l$ is
$$
 \boxed{\displaystyle
 (-1)^{k(k-1)/2}
 \det\left[
   \mathbf1_{\{Y_i=Y_{k+j}\}}
           \int f_i(X)^T C^{-1} f_{k+j}(X)\,d^4X
                        \right]_{1\le i,j\le k}\,dW .}              \tag{1}
$$
Here color is paired by its supplied identity at the common
anchor. The empty determinant is one. With general joint
test $\Phi$, use the permutation expansion of (1) and for
each permutation $\pi$ set $X_{k+\pi(i)}=X_i$ and integrate in
the $k$ positions. The component pairings and anchor equalities
stay inside that expansion. Gauge functions can be any bounded
Borel tests on the fixed observed products. In particular (1)
retains intersections of contacts and arbitrary repeated
spin components.

In the $\mathcal A_s$ norm on those variables the error at
fixed degree $n=k+l$ is bounded by
$$
      C_{n,s}\|\Phi\|_{C^1}
       (a+B^8\sqrt\eta+\eta^3+e^{-cB/\beta}).                        \tag{2}
$$
Indeed place a separate tag for each of the $n$ slots at
each position, of radius one. Apply series (4) with $R=n$,
retaining just the terms with one of each slot, and undo
the ordering by its exterior signs. The estimate sums the
absolute Fourier norms over those positions. Thus multiplication
by a joint test costs its supremum. The mixed source has
one negative per pair. Passing to field order multiplies
the degree $2k$ coefficient by $(-1)^k$, giving (1) with
the indicated determinant sign. On every pair diagonal
the fine measure is exactly $a^4$ per independent position.
Comparing to the cube integral costs the $C^1$ error in
(2), including the common time offset. No inverse powers
of $a$ are hidden in the constants. For the two ordinary
rows the estimate holds also in the absolute sum over
the smooth partition of spectrum (3), with the bound
$C_s\|\Phi\|_\infty(B^8\sqrt\eta+\sqrt a)$.

For countably many separate tests in a bounded $C^1$ ball
with summable radii take the exterior sum at any fixed total
radius. Replacing their discrete entries in series (4)
by the continuum ones costs $C_R a$, by telescoping the
exponential with entry error $C a$ and quadratic norm
bounded by $C R^2$. Exhaust the lists by the nonnegative
majorants of series (3). The same proof applies with
separate compact supports inside the fixed box.

One sequence works for **every fixed** such test and graph:
there is no graph-dependent extraction of the cutoff.
The forms are continuous in the position tests at fixed
geometry by (2). Approximate smooth tests on an exhaustion
of the box by a countable dense set in each fixed geometry.
Haar convolution gives consistency under further subdivision,
and setting any set of sources to zero gives exactly the smaller
list. Spin rotations, gauge rotations at each vertex,
complex conjugation of the readings and permutation signs
can all be evaluated on this same limit. The field expectation
is normalized and multilinear. It does not require a jointly
measurable realization of a random entry indexed by every
point of every affine line.

## 2. Other periods and two orders of limits

Keep the parameters $a,\beta$ of the target at each $j$.
The short period in the transfer estimates can more generally
be taken to be
$$
  N'=36\cdot3^{5j+i},\qquad 0\le i\le C_0 j
$$
for any fixed $C_0\ge1$. Its physical length is $3^i$.
Here $4\log(36\cdot3^{6j})/\log N'$ stays between fixed
positive constants. Apply [cylinder (1)–(2)](wilson_cylinder_transport_dec22.md),
blob **3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f**, with $N'$
and these bounds. For each $N'$ choose the long periodic
direction as a multiple of $N'$ at least $L_*(N')$, or use
the cube if $Z_2/Z_1\le2$. In the latter case a sufficient
condition remains [the signed comparison](wilson_orbit_window_dec22.md)
outside its mass interval, with the stated compact
coupling-to-log bounds. No condition on an aspect ratio is
removed by changing this notation.

For the fixed compact test box and its graph require its
enlargement by two physical units on each side to embed
inside one lift in every direction. All coordinate-monotone
pieces used in (1) and (2) then have spans below their
periods. The $2J+1$ hops of the smooth split have vanishing
physical length. The proof of the simultaneous strip estimate
uses the periods through the transfer hypotheses and these
span inequalities, independently of a terminal grid. The
counts in series §§1–3 use only the fixed physical box.
Thus (1)–(2) hold with constants uniform over all the stated
periods containing this enlargement. In particular they
give the same result with $i\to\infty$ jointly or with $i$
fixed sufficiently large first while $j\to\infty$, followed
by $i\to\infty$. At fixed $i$ these are local readings on
a box with three bounded physical periods. The statement
does not identify a general winding word there.

One may first send $L_1\to\infty$ for each $j,i$ on
multiples of $N'$ with the mass fixed. The proof of
[long-period convergence §3](wilson_thermal_rows_limits_dec23.md),
blob **8377f18618a9781ac65b492894d9b263a0c034fe**,
uses the even top space of the transverse transfer and
the trace-norm convergence of its scaled powers. It applies
to every polynomial Fourier coefficient here: at fixed
cutoff the box, endpoints, intervening hopping words and
the graph are a finite slab. The products in the original
coherent integrals have bounded coefficients on compact
links, and the two end cuts may be put outside the slab.
The $\mathcal A_{s+1}$ version of (1) in series controls
the Fourier tails in $\mathcal A_s$ by $C/(1+l_{\max})$
when truncating every graph label at $l_{\max}$. Therefore
the limit holds for the stated gauge tests, and series (3)
permits exhaustion of source degrees and radii. The
quantitative estimates pass to that first limit. Then either
remaining limit order of the previous paragraph gives (1).
No fixed lower bound for the odd energy gap at growing
transverse size has been invoked.

## 3. Rotation covariance and the topology of the test labels

A proper Euclidean isometry transports the box, rays, graph
and all anchors together. It preserves the partition of
collinear overlaps and the incidences including any inversions
relative to the chosen parameter directions. Independent
Haar variables transform into independent Haar variables.
For the spin lift $S$ of the proper rotation,
$$
   (\gamma_\mu\gamma_\nu)^T C=-C\gamma_\mu\gamma_\nu
       \quad(\mu\ne\nu),\qquad
               S^T C S=C,\qquad S C^{-1}S^T=C^{-1}.
$$
Here $\gamma_\mu^T C=-C\gamma_\mu$ as in
[the charge convention §1](../continuum_20261123/wilson_majorana_reflection.md),
blob **d7a4574ac22ba627f6d8b4b3b849bbd084706143**.
The last identities follow by exponentiating rotations
in coordinate planes and composing. Equation rows transform
as spinors just like ordinary rows. Equivalently use
contragredient test rows under the pushforward. The pair
diagonal, $d^4X$ and the anchor equality in (1) are preserved.
This proves covariance for all translations and all of
$\operatorname{Spin}(4)$ in these limiting distributions
even though the paths approximating the rotated experiment
in general differ at every cutoff from lattice rotations
of the old ones. The bound uses the rotated geometry as
a fixed geometry again.

There is a distinction for moving external labels. If
$U$ is the product around a nondegenerate simple polygon,
the real fundamental character $\operatorname{Tr} U$ has
mean zero and second moment one by Haar orthogonality.
Against a translated copy with no shared interval the
moment is zero, even for arbitrarily small nonzero generic
translations. Thus these unsmeared geometric labels are
not continuous in the Euclidean probability norm.
Treating (1) as a continuous kernel in two independently
movable anchors would likewise be incorrect. As functions
of finitely many rigid placements the limiting readings for
continuous graph tests are bounded and Borel: partition by
collinearity, orientation and ordering of the finitely many
lines and endpoints. On each part integrate the corresponding
finite Haar word. The spin and joint test transformations
are continuous, and anchor equalities are closed conditions.
This gives distributions in smooth placement tests by
integration. In particular a common placement of a word
retains its internal contacts. Independent placement
integrations must use the corresponding equality conditions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
