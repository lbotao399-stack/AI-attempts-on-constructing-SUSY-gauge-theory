# Joint small-plaquette probabilities for the original two magnetic columns

This is a written proof. [The Lean package](README.md) checks the anchors,
finite law, gauge invariance, one-link estimate and a weaker energy
window by a separate real-variable argument. The complex interpolation,
arbitrary orientation trees and matching lower construction below are
additional mathematics. All input files and authors are identified in
the [scope and source record](README.md).

## 1. Statement

Use the original auxiliary P seam. Put $n=\mathrm{b.side}$, $V=n^4$,
$\lambda=1+\beta$, $\beta\ge0$ and let $W_f$ be the fundamental
`coverSquare` of the positively oriented face $f$. Write
$d_f=\|1-W_f\|$ in operator norm and $E=\tfrac12\sum_f d_f^2$.
Let $w$ be the original collar. Divide the gauge weight by
$(e^\beta w(1))^{6V}$. The resulting density is
$$
 G_\beta=e^{-\beta E}\prod_f w(W_f)/w(1).
$$
Fix a `PatchChoice` $p$. Write $Z_z$ for the integral of $G_\beta F_z$
against all normalized link Haar measures and $\mathbb P_z$ for the
corresponding probability. The two choices are

| $z$ | $F_z$ | scale $s_z$ removed from the column |
|---|---|---|
| vacuum | `emptyRead` | $1$ |
| marked | `doubleRead` at $K=3^{p.j}$ and mass $m$, divided by $s_z$ | $m^2(3V)^2$ |

Here $m=\mathrm{b.mass}>0$. The integrals are original unnormalised
Pfaffian and two-insertion integrals after removing the indicated
constants. No Pfaffian division is made at a link configuration. Their
supports are disjoint. The ratios to be compared use their own integrals.
The starting identities are [FineLaw](../overlap_adjoint_20261205/MagneticFine/FineLaw.lean),
[FineQuotient](../overlap_adjoint_20261205/MagneticFine/FineQuotient.lean) and
[BareReadings](../overlap_adjoint_20261205/MagneticSource/BareReadings.lean).

**Pressure.** Uniformly for sufficiently fine original sides, for both
columns and every $\beta\ge0$,
$$
 e^{-C(V+\beta)}\lambda^{-(9V+3)/2}
 \ \le\ Z_z\ \le\ e^{CV}\lambda^{-(9V-9)/2}.                         \tag{1}
$$
For the vacuum the $\beta$ term in the lower loss can be deleted.
In particular if $\beta\le B V$ and $\beta\to\infty$, then
$-\log Z_z/(V\log\lambda)\to9/2$, including logarithmic running.
The logarithm of the original normalized probe divided by $m^2(3V)^2$
is $O_B(V)$ in this range. This error can swamp the probe.

**Joint rate.** Fix six fractions $\eta_{ab}\in[0,1]$ indexed by unordered
pairs of axes. Take $D>C_*$, where $C_*=\mathrm{chartPrice}(p.s)$
bounds $n^2d_f$ at the marked reference. For vacuum alone any $D>0$
works. Define
$$
 H(\eta)=\bigcap_{a<b}
 \left\{\#\{x:d_{x,ab}\le Dn^{-2}\}\ge\eta_{ab}V\right\},
 \qquad
 R(\eta)=\max_{T}\sum_{ab\in T}\eta_{ab},
 \qquad L=\log(n^2/\sqrt\lambda).
$$
$T$ runs over the sixteen spanning trees of the graph on the **four
directions**. Then, for $\lambda\le n^4$,
$$
 -3R(\eta)VL-CV\ \le\ \log\mathbb P_z(H(\eta))\
 \le\ -3R(\eta)VL+CV.                                                 \tag{2}
$$
The constants may depend on $p,D$. They are uniform in the six
fractions, the mass, cutoff, and terminal period subject to the
stated hypotheses. Thus the limit after division by $VL$ is
$-3R(\eta)$ whenever $L\to\infty$ and the fractions are fixed.
The upper bound holds for any fixed $D>0$. The same rate holds for
the adjoint operator chord at threshold $D/n^2$ if $D>2C_*$. Indeed the
adjoint chord is at most twice the fundamental one, and its small
sublevel set in $SU(2)$ lies in two fundamental caps of comparable
radius at $\pm1$, by the eigenangles.

On the logarithmic trajectory the speed $V\log n$ gives $-6\eta$ for
one orientation with fraction $\eta$ and $-18\eta$ for all six at once.
Two opposite graph edges each at fraction one cost $-12$ in these
units. All three edges of a triangle at fraction one also cost $-12$.
Dependencies between the faces matter even in the leading exponent.

## 2. A lower bound that allows different link radii

Here is the needed version of the real integration method of
[running massless pressure](../overlap_adjoint_20261205/running_massless_pressure.md)
and [charge-four source pressure](../overlap_adjoint_20261205/charge_four_source_pressure.md).
We give the argument for the actual magnetic columns, including the
phase issue for the occupied bases and the freedom to use several
local families of frames.

At the vacuum center $A_*=1$ or the corresponding marked center
$A_*=\mathrm{reference}(p.s.\varepsilon,n)$, respectively, we have
$$
 F_z(A_*)\ge e^{-C V},\qquad
 \|1-H_*^2/256\|\le1023/1024,\qquad d_f(A_*)\le C_*/n^2.             \tag{3}
$$
Use $C_*=0$ for the vacuum center. For the first assertion apply
[WideRead](../overlap_adjoint_20261205/MagneticSector/WideRead.lean),
`flat_ball` and `marked_ball`, at their centers and use
[WideThreshold](../overlap_adjoint_20261205/MagneticSector/WideThreshold.lean)
for a common depth. The two floors before division are
$(4\,\mathrm{pointCost}(\mathrm{vacuumD}))^{-6V}$ and
$m^2(2\,\mathrm{complementCost}(p.D,p.s))^{-(6V-4)}/32$.
Division by $s_z$ costs at most a polynomial in $V$ in the marked
formula after cancelling $m^2$. The Wilson slack bound is the
[admission bound](../overlap_adjoint_20261205/MagneticFine/FineGap.lean) at nonzero gauge weight. The centers have that weight
by the last bound and [GaugeLaw](GaugeLaw.lean). For the vacuum,
the square here is the lifted square of the twisted array, including
the transition correction. The spin signs are periodic.

Use seamed forward links $U=A\gamma$ from
[CoverSeam](../overlap_adjoint_20261205/MagneticGrid/CoverSeam.lean).
They are again independent Haar variables. Site frames act by
$U_{xy}\mapsto g_xU_{xy}g_y^{-1}$. The [fixed central plaquette correction](SeamFrame.lean) is retained. A single rooted **site** tree can be frozen
to its seed values in every gauge-invariant integral used here.
Indeed condition on the tree links, solve for the frames from the
root, and use left and right Haar invariance on all other links.
The marked coefficient is invariant by [ColorSource](ColorSource.lean)
and the face law by [ColorGauge](ColorGauge.lean).

Consider a real parameter $t$ multiplying every variable logarithm in
a product of small balls in $\mathfrak{su}(2)$. Each seamed link is
a seed link with at most three exponential factors on its two sides,
of either sign and with repeated variables allowed. All variable
norms are at most an absolute $\delta_0$. Fixed unitary conjugations
are harmless. At zero all links are at the seed. For $|z|\le4$
complexify $t=z$, continuing all inverse factors by inverses.
[BareWilson](../overlap_adjoint_20261205/MagneticSource/BareWilson.lean)
is a fixed stencil of shifted block diagonals with unitary spin factors.
The Hermitian adjoint of the real-parameter shift is continued via the
backward inverse, and $\|\operatorname{ad}X\|\le2\|X\|$.
Consequently $\|H(z)-H_*\|\le C(e^{24\delta_0}-1)$ independently of $V$.
By (3), $H_*^2\ge 1/4$ and $\|H_*\|$ is bounded. Choose $\delta_0$
so that $\|H(z)^2-H_*^2\|\le1/8$. Then
$$
 P(z)=\tfrac12\left[1+\frac2\pi H(z)\int_0^\infty
                    (H(z)^2+s^2)^{-1}\,ds\right]
$$
is holomorphic with bounded norm. The resolvent bound
$(1/8+s^2)^{-1}$ follows by a Neumann series. On the real interval
$[0,1]$ the operator is the actual orthogonal occupied projection.
Its rank $d$ is constant there by continuity.

On the $d$-particle exterior space let $\ell$ be the complex linear
functional given by the first or second reader with the fixed plus
bra, including division by $s_z$. Each unit-field creation has norm
at most one by CAR. Thus $\|\ell\|\le1$ by the normalized sum of
$(3V)^2$ terms for the pair, and by the unit bra for vacuum.
By the paired reality and positivity identities for real inputs in
[BareWeights](../overlap_adjoint_20261205/MagneticSource/BareWeights.lean)
and [BareReadings](../overlap_adjoint_20261205/MagneticSource/BareReadings.lean),
$0\le F_z\le1$ and the reader on the unit occupied ket is real.
To avoid analytically choosing a phase, use
$$
 Q(z)=\ell\,(\bigwedge^d P(z))\,\ell^* .
$$
Here $z$ inside $Q$ denotes the complex parameter with one column
fixed. The exterior operator on the real interval projects onto
the occupied line. Hence $Q(t)=F_z(A(t))^2$ there. On the disk
$|Q|\le e^{CV}$ since $d\le12V$. Also $Q(0)\ge e^{-CV}$.

For clarity, choose a circle between radii $7/2$ and $4$ missing
the zeros. Jensen's formula gives $O(V)$ zeros counting multiplicity
within radius $3$. At a zero-free boundary radius $2<R<3$, divide
out each interior zero $a$ by $R(z-a)/(R^2-\bar a z)$. These factors
have unit boundary modulus and modulus at most one inside. The
remaining zero-free quotient is bounded above in modulus by $e^{CV}$
and below at zero by $e^{-CV}$. Harnack applied to its nonnegative
log deficit from $CV$ bounds the deficit by $O(V)$ on $[1/2,1]$.
Each removed factor has log integral bounded below there by a
uniform negative constant, using $|t-\operatorname{Re} a|/(R+1)$
as a modulus lower bound. Thus the log integral of $Q$ is bounded
below by $-CV$. Applying Jensen's inequality on this interval and
using $F_z\ge Q$ gives, uniformly in all the variable directions,
$$
 \int_{1/2}^1 F_z(A(t))\,dt\ \ge\ e^{-C V}.                          \tag{4}
$$

Suppose the parameterization of the $3V+1$ unfrozen links has one
variable per link and is triangular, each variable entering its own
link by Haar translation, inversion or both, after fixing predecessors.
Let their radii be $0<r_e\le\delta_0/\sqrt\lambda$. Integrate (4) over
independent uniform Euclidean balls of these radii. At fixed
$t\in[1/2,1]$ each exponential variable has density bounded by
$C r_e^{-3}$ relative to normalized Haar by the smooth positive
Jacobian in the chosen chart. Triangularity multiplies these bounds.
If every sampled configuration belongs to a gauge-invariant event $S$,
we obtain
$$
 \int_S G_\beta F_z\,dU\ \ge\
 e^{-C V-C\beta C_*^2}\prod_e r_e^3.                                 \tag{5}
$$
Indeed each real plaquette chord is at most
$C_*/n^2+12\delta_0/\sqrt\lambda$ by telescoping. For sufficiently
large $n$ and small $\delta_0$ the collar ratio is bounded below per
face by a positive constant, and $\beta E\le CV+C\beta C_*^2$.
The integrations used nonnegative functions throughout.

Choose all radii $\delta_0/\sqrt\lambda$ with ordinary independent
link perturbations. This proves the lower half of (1).
For the upper half use $F_z\le1$, the collar ratio at most one,
and [the triangular $3V-3$ estimate](PolarPressure.lean) with
[the one-link bound](HaarBound.lean)
$J(\beta)^2(2\beta+3)^3\le27$. This proves (1).

## 3. Upper bound for arbitrary fractions

The short loss of $O(n^3)$ pivots below costs at most $O(V)$ in the
logarithm since $\lambda\le n^4$. Root any direction tree $T$ and
orient its edges away from the root. For each edge $a\to b$ use the
face with opposite corner $x$ whenever $x_a\ne0$. Its pivot is the
incoming $b$-link of $x$. These are $3(V-n^3)$ distinct pivots.
Order them first by the depth of $b$, next by the ordinary integer
representative of $x_a$. Both $a$-links of this face are earlier or
free. Its other $b$-link is earlier or free since the parent coordinate
decreases without wrapping. This remains true if the child coordinate
wraps. The seam only supplies fixed factors. Hence reverse integration
gives a Haar factor for each pivot, including when it appears inverted.

Drop the collar ratios, the insertion and all unselected heat
factors, each bounded by one. A selected face costs at most
$C\lambda^{-3/2}$. One also required to be small costs at most
$C_D n^{-6}$ by the Haar cap volume in dimension three. In each
tree orientation at least $\eta_{ab}V-n^3$ of the selected faces
must be small. Union over choices of their labels at cost at most
$2^{3V}$. Since $L\ge0$,
$$
 \int_{H(\eta)}G_\beta F_z\,dU
 \le e^{CV}\lambda^{-9V/2}
      \exp\left(-3VL\sum_{ab\in T}\eta_{ab}\right).
$$
Here $n^3L\le2n^3\log n$ is also absorbed. Use a maximizing $T$ and
divide by the lower bound of (1). This proves the upper side of (2).
Exactly the same estimate holds for an absolute integrand bounded by
$G_\beta$, divided by either $Z_z$.

## 4. Lower bound, including disconnected active directions

Sort the six fractions in descending order. Kruskal's rule takes an
edge precisely when it joins two components. At threshold $t$, the
edges already taken span each component of the graph $G(t)$ of
directions with $\eta_{ab}\ge t$. Counting isolated vertices as
components, the number taken is $r(t)=4-\#\mathrm{components}(G(t))$.
No tree can have more edges above the threshold. Integrating in $t$
gives $R(\eta)=\int_0^1 r(t)\,dt$.

Partition sites into at most seven slabs by the active graph given
by $\lceil n\eta_{ab}\rceil>x_0$, with $x_0\in\{0,\ldots,n-1\}$.
In each slab require all faces based there whose orientation is active
to have $d_f\le D/n^2$. This suffices even when some fractions are one.
Use the first and last layers of each slab as boundary, including
the two sides of the periodic cut. At most $14n^3$ sites are boundary.
An edge between distinct slabs has two boundary endpoints. Every face
crossing slabs has all four vertices on the boundary. Treat every
edge with two boundary endpoints as small around its seed whenever
it is free, regardless of orientation.

In each slab let $C_1,\ldots,C_k$ be the components with at least
two axes. Put $s=\sum_i |C_i|$. Choose one distinguished axis per
component. If $k>0$, use the distinguished axis of $C_1$ as the
primary direction. When $k=0$ use any axis as primary. Work on the
interior vertices and join consecutive vertices along the primary
direction, omitting the wrap in that direction. The result is a
forest of lines with $O(n^3)$ roots per slab. Over all slabs it is
a forest with $V-O(n^3)$ edges. Extend it to a rooted spanning site
tree using $O(n^3)$ additional links of the periodic lattice.
Freeze that tree at its seed values as in §2.

For each secondary component $C_i$, $i\ge2$, take the analogous
interior lines along its distinguished direction. At each nonroot
vertex $v$ of such a line introduce a separate frame variable $h_i(v)$
in the large ball, except at endpoints of any added site-tree edge.
Set all omitted frame values to the identity, including boundary
vertices. There are $V_{\rm slab}-O(n^3)$ free frames per secondary
component, where $V_{\rm slab}$ counts all vertices of the slab.
The frame at a vertex is local to its component of directions.
These extra variables enter actual links. They are never divided out
as a second gauge symmetry.

Let $\delta=\delta_0/\sqrt\lambda$ be the large radius and
$r=\epsilon/n^2$ the small one, where
$0<\epsilon<\min(\delta_0,(D-C_*)/4)$. On a link in a secondary
component with at least one interior endpoint in its slab, put
$$
 U_{xy}=h_i(x)\,\exp X_{xy}\,U_{*,xy}\,h_i(y)^{-1}.                  \tag{6}
$$
Use the same formula with identity frames for the primary component,
any isolated directions and the boundary-to-boundary links.

* On the site tree take $X=0$. The primary lines are unrotated and
  both endpoints of added edges have identity frames.
* A free frame variable uses the incoming link of its line as its
  own coordinate. Take $X=0$ there. No such link is on the site tree.
* For all remaining free links in active components and all remaining
  free boundary-to-boundary links, take an independent logarithm of
  radius $r$. Use radius $\delta$ on the other free links.

Read the frame coordinates along each line from its root, and then
the link logarithms. At the step determining a frame, its predecessor
is known. Equation (6) is then a translated inversion. Every other
step is a two-sided translation. This is exactly the triangular
parameterization in (5) and has one independent coordinate per
unfrozen link. All frames and logarithms are scaled by the same $t$
in (4).

On each required face within a slab the two directions belong to the
same component. All intervening frames cancel, with a conjugation
at the base which preserves the chord. This also holds for the
fixed central correction in the lifted square. Boundary endpoints
carry identity frames. For a face crossing a slab edge all four
links are boundary links. Hence the required chord is at most
$(C_*+4\epsilon)/n^2$ throughout the construction. There is no
condition on a mixed face between distinct components beyond the
ordinary small-ball bound used in (5).

For a slab with $k>0$ the count of small logarithms is
$$
 sV_{\rm slab}-V_{\rm slab}-(k-1)V_{\rm slab}+O(n^3)
  =(s-k)V_{\rm slab}+O(n^3).
$$
Indeed the site-tree lines use one coordinate direction and each
secondary frame uses one more. With $k=0$ the count is $O(n^3)$.
Rounding each fraction up changes the threshold integral by at
most $6/n$. The total number of small logarithms is therefore
$M=R(\eta)V+O(n^3)$. In (5) the product of radii cubed is
$$
 \delta^{3(3V+1)}(r/\delta)^{3M}.
$$
Taking logs, using $\beta\le V$, and dividing by the **upper** bound
of (1) proves the other half of (2). A construction that freezes all
links of a second disconnected component at small radius would
incorrectly pay an additional direction. The secondary frames are
essential for the claimed rate.

## 5. Consequences and scope

For $\lambda\le n^4$ and $L\to\infty$, take the threshold fraction
$A/L$ in just one orientation and use §3. With $A$ large enough the
probability of exceeding this fraction in any orientation is at most
$e^{-V}$ for large sides, by a six-term union bound. The same
conclusion holds for the absolute two-source density with any two
site profiles of modulus at most one, normalized by the integral
of the positive probe column. Indeed its modulus after division by
$s_z$ is bounded by one before multiplication by $G_\beta$ using
[Dominance](Dominance.lean) and [SourceTail](SourceTail.lean).

There is also a thermal window for all $\beta\le BV$. In either
column, the complement of
$$
 c_B V/\lambda < E < C_B V/\lambda
$$
has probability at most $e^{-V}$ for suitable fixed positive constants.
For the lower tail multiply by $\exp(tE)$ and tilt to $\beta+t$ with
$t=A\lambda$. On the event this costs at most $\exp(A c_B V)$.
The unrestricted gauge upper bound of §2, divided by the column
lower bound, costs at most
$e^{C_B' V}\lambda^6(1+A)^{-(9V-9)/2}$.
Choose $A$ large and then $c_B$ small. For the upper tail with
$\beta\ge1$ tilt to $\beta/2$. This gains
$\exp(-C_B V/4)$ at cost at most
$e^{C_B' V}2^{9V/2}\lambda^6$. For $\beta<1$ use $E\le12V$.
The constants can absorb the sum of both tails and give any fixed
exponential rate. The same proof gives the absolute two-source
estimate just stated. Combining the two events and using
[the scalar division estimate](Excision.lean) therefore preserves
the finite ordered limits of the joint normalized pair in
[RemovalLimit](RemovalLimit.lean), whenever those limits exist.

These rates concern a fixed positive probe and its vacuum, on
the original auxiliary side. They give neither a uniform positive
limit of the ratio nor existence of an interacting limit. The
smooth reference fixes a useful anchor for integration, while its
nearby fields can have exponentially negligible relative weight.
No conclusion here transfers this auxiliary law to the physical
four-antiperiodic-spin vacuum or removes a supplier of the full gap
theorem without further argument.
