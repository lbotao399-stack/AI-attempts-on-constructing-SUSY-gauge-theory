# A single Wilson contact matrix on local patches, rays and the three nested path choices

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14.2, C18, D02.2, D04.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the thermal integral](wilson_zero_volume_target_dec24.md),
[propagation (1)](wilson_zero_volume_propagation_dec24.md)
and [patch (1)–(4)](wilson_zero_volume_patch_dec24.md)
through **855de1444db5830b5b19c65d55668ed6aa04303b**.

## 1. What can be kept while averaging a line

Take a prescribed interval of $L$ successive bonds on one
axis line, $1\le L\le N$, each used once. Keep the **entire**
exterior, meaning all links outside that interval.
Under $\mathbb P_m$, in total variation mass,
$$
 \boxed{\displaystyle
  \left\|\operatorname{law}(\text{exterior},U_1\cdots U_L)
       -\operatorname{law}(\text{exterior})\otimes dg\right\|
          \le C\sqrt{\beta/L}+C e^{-cV}.}                           \tag{1}
$$
Here $dg$ is probability Haar on $SU(2)$ and the $U_j$ are
in path order, inverted for a negative run.
This estimate concerns a full product. It retains no interior
links of that interval outside the product.

Condition on an exterior passing the test of patch §2 for
a straight segment. Write $Y_j=U_1\cdots U_j$, $Y_0=1$.
For a unit anti-Hermitian Pauli direction $X$ with eigenvalues
$\mathrm i,-\mathrm i$ act simultaneously by
$$
      Y_j\longmapsto e^{z j X/L}Y_j,\qquad
      U_j\longmapsto Y_{j-1}^{-1}e^{z X/L}Y_{j-1}U_j
                       \qquad(z\in\mathbb R).
$$
This is a one-parameter group preserving product Haar since
the prefix coordinates preserve product Haar. Derivatives
of each link through order two are bounded by $1/L$ and
$1/L^2$. The absolute second derivative of the gauge log
density is at most $C\beta/L$ by bounded incidence and
the product rule.

For the Pfaffian use $P$ on the whole axis line. The first
two derivatives $D',D''$ have both ends on $P$, rank at
most $C L$ and norms at most $C/L,C/L^2$ by the hop stencil.
On the whole real orbit, propagation (1) gives
$$
 \left|\frac{d^2}{dz^2}\log p\right|
  =\frac12\left|\operatorname{Tr}
       (D^{-1}D''-D^{-1}D'D^{-1}D')\right|\le C/L .
$$
Cyclically insert $P D^{-1}P$ at every inverse.
The denominator cannot vanish on this exterior.
For the smooth positive conditional density $q$ relative
to product Haar, the integral of its second derivative
along this action is zero. Thus
$$
       \int q\,|(\log q)'|^2=-\int q\,(\log q)''
           \le C\beta/L,\qquad \int |q'|\le C\sqrt{\beta/L}.
$$
Integrate the derivative of the density over any translation
of size at most $\pi$, using invariance of product Haar.
The terminal product has been left multiplied by $e^{z X}$.
Every group element occurs for some such $X,z$.
Average that multiplier by independent Haar, then integrate
over the physical exterior, paying twice the failure
probability on the other exteriors. This proves (1).

In particular, for any group word in which this interval
occurs once as a contiguous run and which otherwise avoids
its bonds, the expected adjoint entry costs at most the
right side of (1) times the bound on the other factors.
All other factors may depend on the exterior. This uses
$\int\operatorname{Ad}(g)\,dg=0$.
If a fixed list of observed fundamental products each has
one such private interval, replace one product at a time.
The others are exterior measurable at that replacement,
and independent Haar variables from earlier replacements
may be retained. Left and right exterior multipliers and
inversion preserve Haar. Thus the total variation errors
add, irrespective of any additional shared bonds.

## 2. Generators on one support

Use a fixed compact physical box in a lift with a fixed
positive margin from the seams. At a site $x$ in this box
multiply a smooth compact spin profile at $ax$ by $a^2$
and by one of the following color columns $h_x$, independently
for every tag. Allow complex conjugate columns and fixed
spin matrices. Counting products of color vectors below
use the bilinear adjoint metric.

1. Take any fixed adjoint-equivariant function of the
   spacetime patch in [patch §3](wilson_zero_volume_patch_dec24.md)
   with the same continuity and polynomial growth requirements.
   Identify a covector by the Euclidean color metric.
   Include all six linear clovers $Y=F/g$, the columns of
   $(YY^T)^{-1/2}Y$, and the ordered frame of two negative
   spatial faces in [local §1](wilson_slice_local_dec23.md),
   blob **3c592fc6e0ea3eeafdee90525352aab668b56c07**.
   The nonlinear examples are zero at deficient rank.
   Their Gaussian rank exceptions have measure zero by
   [planes §1](wilson_clover_planes_dec23.md) and
   [two faces §3](../overlap_adjoint_20261205/overlap_slice_gaussian_dec23.md).
2. Take a color component at a fixed anchor transported to
   $x$ by the sampled ray in [geometry §2](wilson_radial_geometry_dec23.md),
   blob **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
3. Take a color component at the lower corner of a nested
   cell transported to $x$ by any of the three choices in
   [frames §1](wilson_thermal_rows_frames_dec23.md),
   blob **a1dfe0dd47ae00fa9ebedd457a29730611308fab**.
   Use the descending ternary tree in order $t,x,y,z$
   within each place, the four runs $x,y,z,t$ or the six
   runs $y,z,x,t,x,t$ there with $P=\lceil\beta^{14}\rceil$.
   Here $P$ denotes the short run length. Use the common
   grid with fixed physical widths $1/(36\cdot3^k)$ for
   finitely many fixed nonnegative $k$, so the fine widths
   are $3^{j-k}$. All cells used must fit the lift. The
   combinatorics of frames §§1–2 only uses the nested powers,
   the specified coordinate orders and $P$ much smaller
   than the least fine width. The periods of that theorem
   are unnecessary in (1).

Use finite sets of patch functions, anchors and geometric
choices at a time. Include observations on any fixed finite
polygonal graph in [geometry §1](wilson_radial_geometry_dec23.md)
and the required finite grid edges. Subdivide overlaps and
identify all repeated segments and their reverses. The
polygon rule on an axis edge is the straight product after
exact cancellations, so includes the grid edges with the
same shared variables. Denote the fundamental products on
distinct elementary segments by $W$. By the private runs
of geometry §1 of length at least $1/(2a\lceil a^{-1/4}\rceil)$,
(1) gives
$$
                \|\operatorname{law}(W)-dW\|\longrightarrow0       \tag{2}
$$
where $dW$ is product probability Haar. The polygon path
assignment commutes exactly with subdivision.

## 3. The mixed entries

For an equation at label $i$ and an ordinary row at label
$j'$ put $M_{ij'}=v_i^T C^{-1}v_{j'}$. Define the following
color pairing $G_{ij'}(X,W)$ at a common physical position $X$.

* For two local columns take $\mathbb E_{\rm G}(h_i\cdot h_{j'})$
  in their **common** patch of linear curls.
* For two rays take the color metric at equal anchors,
  zero at distinct anchors.
* For two corner columns take the component of the
  connector from the ordinary corner to the equation corner
  in frames §1. Thus two trees retain their path between
  nested corners. Two four-run paths retain the straight
  first-axis connector if the $y,z,t$ corner coordinates
  agree. Two six-run paths retain the first-run connector
  in $y$ if the $z,x,t$ corner coordinates agree.
  Identity is included for coincident corners of the same
  type. All other corner combinations give zero.
* Between any two different numbered families of §2 take
  zero.

All translations use the common spin lift. For profiles
uniformly bounded in $C^1$ and any fixed $1\le p'<\infty$,
$$
 \boxed{\displaystyle
   \left\|M_{ij'}-\int f_i(X)^T C^{-1} f_{j'}(X)
                           G_{ij'}(X,W)\,d^4 X\right\|_{L^{p'}(\mathbb P_m)}
                       \longrightarrow0 .}                         \tag{3}
$$
For arbitrary deterministic bounded profiles use the
corresponding $a^4$ site sum in place of the integral.
The errors are uniform at the prescribed geometries.
The local case follows from patch (4) and the nonzero
transport rules by exact cancellation, outside layers
of vanishing volume as in frames §2. Quadrature only
crosses finitely many fixed cell faces.

### Vanishing pairings

Truncate local functions first to a fixed norm bound.
The truncation cost tends to zero in every fixed $L^{p'}$
uniformly by patch (1), the bounded geometry and the
triangle inequality for the site sum. For bounded functions
it suffices to prove convergence in second mean, since the
whole entry has a fixed bound. Expand its squared absolute
value, with two independently summed positions $X,Z$
and weights of size at most $C a^8$. We exhibit a private
run of the paths in this product outside a set of pairs
of vanishing weighted volume. A private run inside either
local patch is disallowed. Use (1) on the other pairs.
Every run below has length at least $\lceil\beta^2\rceil$
eventually, so this costs $o(1)$. Exterior factors include
the unaltered matrices and both endpoint patches.

* For a zero pairing of two corner choices at $X$ use
  the moving interval of frames §2 after the common runs
  have canceled. The excluded layers have volume
  $O(aP+1/P)$. The interval has length at least $P/3$.
  At least one transverse coordinate of its line is a
  coordinate of $X$ in lattice units, possibly shifted by
  $-P$. Holding $Z$ fixed, at most $C(1+\log(1/a))$ lines
  occur in its two paths. Each fixes that coordinate to
  one of a bounded number of values for each possible
  direction. Their union costs $O(a(1+\log(1/a)))$.
* For a local patch and a four- or six-run column, use
  the final time segment at $X$, omitting the last bounded
  number of bonds and staying at least $P/4$ bonds from
  the endpoint. Outside a layer of volume $O(aP)$ this
  leaves at least $P/3$ private bonds before accounting
  for $Z$. The preceding moving-line count applies also
  to the finitely many bonds of the patch at $Z$.
* For a local patch and a descending tree, use the paired
  ternary places of [the geometric argument §1](../overlap_adjoint_20261205/overlap_tree_window_cells_dec24.md)
  with the axis order used here. Take $w_0$ the least
  ternary power above $4\lceil\beta^2\rceil$, take
  $J=\lfloor\log_9\beta\rfloor$ and $w=9^Jw_0$. This
  divides every fine cell width eventually. The fraction
  of endpoints for which all $J$ four-coordinate offsets
  in base nine just above $w_0$ have at most one nonzero
  coordinate is $(33/9^4)^J$. At any other endpoint take
  a pair with two or more nonzero coordinates. At scale
  $d=9^k w_0$ below that pair, the last nonempty run
  in the two places has at least $d$ bonds. In its final
  $d$ bonds a transverse coordinate is nonzero modulo
  $9d$ relative to the grid. Use an interior interval
  of $\lceil\beta^2\rceil$ bonds at distance at least
  $\lceil\beta^2\rceil$ from the end. It avoids the
  patch at $X$ by coordinate monotonicity. Above the
  width-$w$ cell all paths to $Z$ have only grid transverse
  coordinates modulo $w$. Their lower runs stay in the
  cell of $Z$. Exclude $|X-Z|_\infty\le 3aw$, of vanishing
  pair volume. The interval now avoids the other tree
  and both patches. The fraction count applies in a
  finite union of complete physical cells covering the box.
* Suppose a ray occurs at $X$. In the case of two rays
  at that position their anchors are distinct. View the
  discrete sums as integrals on the fine site cubes of
  positions in a common bounded region. For almost every
  fixed pair of continuous positions, the first straight
  segment ending at $X$ has positive length, with at
  least two nonzero coordinate displacements. Its interior
  contains a subinterval a positive distance from $X,Z$
  and from every other ray at $X$ or $Z$. Indeed the
  exceptions requiring collinearity or a coincidence
  have Lebesgue measure zero. This conclusion concerns
  rays only. There may also be corner paths.
  By [geometry §2](wilson_radial_geometry_dec23.md)
  the rounded path of the first ray has at least
  $c_X\lceil a^{-1/4}\rceil$ complete steps in that
  interval eventually, with $c_X>0$ allowed to depend on
  both positions. Each contains a run on a maximal
  displacement axis of at least
  $c'_X/(a\lceil a^{-1/4}\rceil)$ bonds. Their transverse
  lines are distinct, since the second nonzero coordinate
  advances strictly from step to step for small $a$,
  including with a negative sign. The at most
  $C(1+\log(1/a))$ lines of all corner paths in the
  squared product cannot meet **in a bond** every such
  run. The local patches and the other rays already miss
  the interval by the positive margins and the vanishing
  rounding error. The chosen run is used once by the
  first ray by monotonicity. The indicator of failure
  thus tends to zero almost everywhere. Bounded convergence
  proves the volume assertion, uniformly in the profile
  weights.

This proves (3) by a second moment in the actual physical
law. In particular the zero cases are small before taking
the expectation of products of the mixed entries. We have
not replaced the matrix between nested tree corners by an
independent random matrix for each use.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
