# Local Wilson observations of arbitrary polynomial growth

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14.2, C18, D02.2, D03.2.2, D04.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original thermal law](wilson_zero_volume_target_dec24.md)
and [propagation (1)–(6)](wilson_zero_volume_propagation_dec24.md)
at **23d637a6f06af4e69e8b121924f220809314ce06**.
In particular the original mass may be zero and
$\beta=4\log(1/a)$ with no upper bound on the outer volume.

## 1. Moments on any prescribed set of faces

Use $E_f=1-\tfrac12\operatorname{tr}_{\mathbf2}U_f$ for
the Wilson deficit of a face $f$. For every nonempty set
$J$ of distinct elementary faces, including any time faces,
$$
 \boxed{\displaystyle
     \mathbb E_m\exp\left(c\beta
                  \sum_{f\in J\ {\rm faces}}E_f\right)\le e^{C|J|}.} \tag{1}
$$
Here is the volume and mass check.

First, under all four antiperiodic signs, the exponential
of $\beta/2$ times the **whole** deficit sum costs at most
$e^{CV}$. For the Pfaffian use $p\le C^V$ by the stencil
norm and the lower bound [cubes (5)](wilson_zero_volume_cubes_dec24.md).
For the pure probability, after subtracting the same constants
the needed ratio is that of the pure integrals of the deficit
at $\beta/2$ and $\beta$. For the upper integral drop the
wrapping faces. For the lower one retain them at cost
$e^{-C\beta N^3}$. On the open cube use the pure estimate of
[tile §4](wilson_clover_tile_dec23.md),
blob **25c392c8adf599f22700c05b70bf3e4bef21c424**.
This costs $e^{CV}$ and $\beta/N$ stays bounded.

Next use the scalar inequality
[closed cells (2)](wilson_cell_seminorm_dec15.md),
blob **88274f3741579bf313441e193abba53de222231a**,
with closed cells of two bonds per side and $N/2$ even.
Only its exact transfer step is used. Indeed with
$m>-1$ the spatial one-body matrix on any cut is at least
$(1+m)1$. The slab kernels contain two full transitions.
The scalar factors are bounded at each cutoff. Taking an
adjoint reflects the links and conjugates the scalar. Trace
Hölder on the $N/2$ slabs uses the alternating products of
each slab and its adjoint, removing the unitary parity at
the seam. Repeat in the four directions, using the [canonical
transfer §§2–4](wilson_signed_pressure_dec12.md),
blob **893f67f7d8ca929e450324d9ac63a467876355fd**, and
[coherent gluing §§3–4](wilson_random_reflections_dec12.md),
blob **18bf06f1fc5107f8d4afac954b0e5d38fa4f3ac8**.
Shared cut links are integrated once. No large-cell or
nonzero-mass bound from the application there enters this
identity.

Assign each face to one containing closed cell. For each
occupied cell reflect the product of its factors throughout
the torus. Every face in the repeated list occurs at most
$2^4$ times because within a cell the original faces were
distinct and any boundary belongs to at most $2^4$ cells.
For $c\le1/32$ the resulting integral in all-antiperiodic
units is bounded by the whole-volume bound above. Each
cell costs the power $16/V$ of this estimate. There are
at most $|J|$ occupied cells. Restoring the physical
denominator costs at most two in total by propagation (6).
This proves (1).

Let $n=a^{-4}$. For every fixed integer $k\ge1$ and
deterministic set of at most $C_1 n$ faces,
$$
    \Pr_m\left\{\sum_{f\in J\ {\rm faces}}(\beta E_f)^k
                         > C_k n\right\}
                   \le e^{-c_k n/\beta^{k-1}}                      \tag{2}
$$
for large $j$. To see this, write $X_f=\beta E_f$.
If $0<t\le c/[2(2\beta)^{k-1}]$, then
$0\le e^{t X_f^k}-1\le C_k t e^{c X_f}$ since
$X_f\le2\beta$. Expand the product of one plus these
nonnegative increments and use (1) on each subset.
The exponential moment is at most $(1+C'_k t)^{|J|}$.
Choose the displayed upper endpoint of $t$ and use Markov.
In particular a polynomial of any fixed growth degree on
a fixed translated patch has uniformly bounded moments
of every fixed order. The corresponding empirical moment
over any prescribed compact box is bounded off an event
as in (2), with adjusted $k$.

## 2. Open comparison in a physical tile

Take an open subcube of $n_0$ sites per side with
$c_0/a\le n_0\le C_0/a$ and $n_0\le N/4$.
Its volume in sites is $V_T$. Write $\mathbb P_{{\rm g},T}$
for the open pure law of just its internal bonds. For any
event $E$ on these bonds, $L=\lfloor\beta^{1/12}\rfloor$,
$$
 \boxed{\displaystyle
  \mathbb P_m(E)\le
     e^{C V_T/L}\mathbb P_{{\rm g},T}(E)^{1/2}+C e^{-cV}.}           \tag{3}
$$
Use the tiling in [cubes §2](wilson_zero_volume_cubes_dec24.md).
Discard all side-four cubes touching the tile. For large $N$
they use at most a quarter of the sites, including any outer
layer. Except with probability $e^{-cV}$ at least half the
original number of cubes are good among the remaining ones,
by the subset estimate preceding cubes (3) with $b$ small.
This exterior test ensures passage of the torus for every
choice of interior links. The same observation works if the
set of variable links is a single straight segment of length
at most $N$, by discarding the cubes touching its vertices.

On each such exterior, changing one internal link along a
unit-speed geodesic costs at most $C$ per unit length in
$\log p$. The derivative is
$\tfrac12\operatorname{Tr}(D^{-1}D')$. The two endpoints
support both sides of $D'$ and its norm is bounded by the
fixed adjoint representation and stencil. Use propagation
(1) on two sites, throughout the change. Thus in
[tile §3](wilson_clover_tile_dec23.md) one can work with
$p$ itself. Divide the tile into boxes of sides in $[L,2L]$.
The bonds between boxes and those in the boxes touching
the outside boundary cost at most $C V_T(1/L+L/n_0)$.
Gauge fix the increasing-axis trees of the inner boxes,
preserving all exterior links. Set their other bonds to
one at the cost $C v_Q\sqrt{L E_Q}$ in a box $Q$ of
$v_Q$ sites and total internal deficit $E_Q$ as in tile §3.
By completing the square, this is at most
$\beta E_Q/L+C v_Q^2 L^2/\beta\le\beta E_Q/L+C v_Q/L$.
Consequently for the sum $E_T$ of internal deficits,
$$
               |\log(p/p(1))|\le C V_T/L+\beta E_T/L ,
$$
where $p(1)$ keeps the same exterior. The omitted boundary
plaquettes cost $C V_T\beta/n_0$ in the logarithm.
Apply the exponential moment of the open law from tile §4
at both signs of this last interior tilt, using Jensen
below and Cauchy–Schwarz above. This proves (3).

## 3. Every finite plaquette patch in spacetime

Use a fixed finite list of oriented faces at fixed lattice
offsets from a site $x$, with any fixed bounded paths
transporting their color to $x$. Include all four directions.
Let $X_x$ be the list of vectors $\sqrt\beta\,\boldsymbol q_f$
in that frame. Use the centered Gaussian law of the
corresponding linear curls, with independent colors and the
one-color orthogonal projection onto curls in four dimensions.
More precisely use the limit of that projection on periodic
grids for the fixed faces. An oriented reversal changes the
sign of the corresponding row. A repeated face uses the
same variable. Bounded parallel transports become identity
in the local calculation. Write $\mathbb E_{\rm G}$ for this
law, which need not be nonsingular.

For a scalar $F$ invariant under simultaneous color rotations,
assume fixed polynomial growth and continuity except on a set
of Gaussian measure zero in the ambient array space. For any
fixed $p'\ge1$ and deterministic complex weights $|w_x|\le1$
supported in a fixed compact lifted box,
$$
 \boxed{\displaystyle
   \left\|a^4\sum_{x\ {\rm sites}}w_x
       \left(F(X_x)-\mathbb E_{\rm G} F\right)
                                \right\|_{L^{p'}(\mathbb P_m)}
                              \longrightarrow0 .}                   \tag{4}
$$
The convergence is uniform in such weights, in the mass and
in all the stated periods. There is no supremum over weights
inside this norm. A bounded fixed extension to any set of
deficient rank of Gaussian probability zero is allowed when
the stated continuity condition holds.

First take $F$ bounded Lipschitz. Cover the support with a
fixed number of tiles as in §2, using a smaller box within
each tile to keep a fixed margin for the paths. Split the
sum among these tiles deterministically. The spin seam
does not affect link observations. In a tile use the
open comparison of [the chart §§1–2](../overlap_adjoint_20261205/overlap_slice_gaussian_dec23.md),
blob **c920957dcf576c378a5e22941f9d35d52ec70686**, with
collar quotient one as in [planes §2](wilson_clover_planes_dec23.md),
blob **4680a29d74770166edeb177ccaf229aaaa8f5302**.
For clarity the application is as follows.

* Use boxes of sides between $L$ and $2L$, omitting a
  fixed boundary thickness to retain every face and path.
  The omitted fraction is $O(1/L)$. In the increasing-axis
  tree gauge on boxes with $\beta E_Q\le A v_Q$ every link
  differs from one by at most $C_A L^{5/2}/\sqrt\beta$.
  The scaled quaternion vector of a face differs from the
  scaled linear curl by at most $C_A\sqrt\beta L^5/\beta
  \le C_A/L$. The same bound allows conjugating the face
  by its fixed path, since its vector length is at most
  $C_A L^{5/2}$ after scaling. Orientation signs and duplicate
  rows are preserved.
* On the open pure measure the fraction of sites in the
  other boxes exceeds any fixed positive number with
  probability $\le e^{-c V_T}$ eventually. Indeed retain
  $\beta E_Q/4$ on those boxes as in the cited chart, choose
  $A$ sufficiently large, and pay $C V_T(1+\log\beta)/L$
  in the log for the common comparison. At fixed set of
  such boxes dominate the remaining chart by independent
  projected Gaussians of relative precision $1-C_A/L$.
  Enlarge these Gaussians to all boxes, and remove the
  omitted fraction from the sum at a cost bounded by
  that fraction times a fixed constant. The possible sets
  cost $O(V_T/L^4)$ in the log. This comparison concerns
  only the pure open integral.
* The linear map to all retained patches has bounded
  operator norm by the orthogonal projections and fixed
  multiplicities. The sum in (4) evaluated on these
  Gaussian lists is therefore Lipschitz with constant
  $C/\sqrt{V_T}$. At every fixed positive excess its real
  and imaginary parts have exceptional probability at most
  $C e^{-c V_T}$ by Gaussian concentration.
* The mean of this sum tends to zero. Indeed in the proof
  of [planes (4)](wilson_clover_planes_dec23.md) replace the
  clover average by the fixed patch list. The map still has
  bounded norm. Deleting crossing faces leaves the open
  curl range as the restriction of the periodic one.
  Extend the open range by zeros. The projected subspaces
  have an intersection of codimension at most the number
  of crossing faces in each, so their projection difference
  costs at most $C V_T/L$ in trace norm. The changed precision
  has the same cost. Pinching onto the individual patch blocks
  gives this bound for the sum of covariance discrepancies.
  The periodic compressed blocks converge to the stated
  Gaussian covariance by the Fourier formula for the curl
  projection, a bounded multiplier continuous off zero
  with value zero there, times finitely many translation
  phases. Thus all but a vanishing fraction of blocks have
  covariance arbitrarily close to the specified one.
  Positive square roots are continuous also at a singular
  matrix. Coupling to the same fixed-dimensional standard
  normal gives convergence of the bounded Lipschitz means.

Together these estimates give a pure exceptional probability
$\le C e^{-c V_T}$ for each fixed error after making the
omitted fraction sufficiently small. Apply (3). Boundedness
then gives (4) in every indicated norm.

For completeness the actual one-site laws converge weakly
to the Gaussian on the **whole list**. Test a bounded
Lipschitz function averaged first over a common adjoint
rotation. Both laws have this invariance. Translation
invariance recovers its mean at one site from (4) with
constant weights on a smaller cube of fixed positive
physical volume. This works for every sequence of the
allowed parameters. Approximate the given $F$ in Gaussian
$L^{p'}$ by bounded Lipschitz functions, averaging the
approximants over color. The $p'$th powers of the errors
converge in expectation to the Gaussian ones by weak
convergence at continuity points and uniform integrability
from (1). The triangle inequality on the weighted sums
proves (4) for the original $F$. This includes products
of any fixed finite list of such polynomial-growth
observations when all of their exceptional sets are null
in the common Gaussian law.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
