# Three transverse coordinates on the rounded ray paths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **d183397cc627d42af73e3311c399e582060f92a0**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the ray and polygon geometry in the common compact lift of the selected period, including its margins. We count exceptional sets in the original four-dimensional grid. There is no averaging assumption on the gauge field in the counts.

* [Rays](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Measured](overlap_spectrum_limits_dec25.md)
  **2f19428dc3e6a3ba6589a983ed6b1277fa321221**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Grid](overlap_division_graphs_dec25.md)
  **aa92b448538733531227348424686c86db543746**.
* [Means](overlap_folded_means_dec24.md)
  **9a9724ceb3d332ff86eafeb3b1bb0f3c03dca5db**.
* [Cells](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Endpoint](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Passage](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.

## 1. A ray against another path at the same site

Put $a=a_N$, $y=x_N$, $M_0=\lceil a^{-1/4}\rceil$,
$\eta=1/M_0$, $D_*=\lceil y^6\rceil$. Use physical
coordinates for points and count each fine site
with volume $a^4$. Use $X$ for the position
being summed. A further list of fixed walks
can read at most
$$
                        C(1+y)^C M_0
$$
straight runs, including individual bonds, at
arbitrary fixed positions. This includes all
of $W$, with nonaxial representatives left
in place. Include the common periodic images
when testing for shared bonds. Call a straight
stretch of at least $D_*$ bonds free when it
is used once and none of the other specified
products uses its bonds.

Take a ray from the fixed anchor $Y$ to $X$
and one of the following paths.

* A grid path of Endpoint §1 to $X'$, where
  $|X'-X|_\infty\le C aD_*$.
* A ray from a different fixed anchor $Y'$
  to such an $X'$.

Outside a set of $X$ of volume at most
$$
                         C(1+y)^C a^2,                             \tag{1}
$$
the first ray has a free stretch. Equal anchors
with the identical endpoint instead give exact
cancellation in a mixed pair by orthogonality.

To prove (1), retain the actual division rule
of Rays §2. For an axis $\mu$ in step $k$
($1\le k\le M_0$), the line has, in each
transverse direction $\nu$, the rounded coordinate
$$
      (1-u)Y_\nu+uX_\nu,\qquad
          u=\begin{cases}
                k/M_0&\nu<\mu,\\
                (k-1)/M_0&\nu>\mu .
             \end{cases}                                         \tag{2}
$$
Here subscripts on the points denote Cartesian
coordinates in the given Euclidean grid. Coordinate
rounding alters each by at most $a$. On the
middle third of the steps all three coefficients
$u$ are at least $1/4$. Matching a fixed parallel
line restricts each of three coordinates of $X$
to length at most $C a$ including the counting
mesh. Thus the cost of all coincidences there
with the fixed list is at most
$$
              C(1+y)^C M_0^2 a^3\le C'(1+y)^{C'}a^{5/2}.            \tag{3}
$$
The estimates for small $a$ allow all boundedly
many lifts of a coordinate.

Exclude positions at which fewer than two
coordinate displacements from $Y$ exceed
$100a M_0D_*$ in absolute value. This costs
at most $C(a M_0D_*)^3$. On either of two
large axes every interval has length at least
$100D_*-2$ in bonds. On choosing one of
these axes for the run, the other makes its
lines different on all the middle steps.
Thus the $C(1+y)^C$ parallel runs of a grid
path, even one chosen depending on $X$,
cannot occupy them all. This proves the
first alternative.

For a second ray consider one middle step
of the first, for example $k=\lceil M_0/2\rceil$,
in a large direction. A step $k'$ in the
second ray along the same axis has the three
coefficients $u'$ of (2) with $k'$ instead
of $k$. If $k'=k$, any shared bond is
within $C\eta+2a$ of the initial division point
of each step in the common lift. Comparison of
the two real division points gives
$$
   (1-(k-1)/M_0)|Y-Y'|\le C\eta+C a(1+D_*),
$$
contradicting the fixed anchor separation.
This uses only the full separation, uniformly
even when one transverse difference is small.

If $k'\ne k$, in each transverse direction
matching requires
$$
 \left|(u-u')X_\nu+(1-u)Y_\nu-(1-u')Y'_\nu\right|
                                  \le C a(1+D_*).
$$
Now $|u-u'|=|k-k'|/M_0$. Counting all such
directions, step choices $k'$ and four choices
of the long axis costs at most
$$
       C M_0 \big(aM_0(1+D_*)\big)^3
                             \le C'(1+y)^{C'} a^2 .                 \tag{4}
$$
This proves (1), without first fixing the
offset $X'-X$.

## 2. Two free endpoints and distinct anchors

Let $X,Z$ both vary, on rays from $Y,Y'$
respectively. Assume $Y\ne Y'$ and keep
the fixed list in §1. Except on a set of
$X$ of volume at most
$$
                       C(1+y)^C a^{3/4},                           \tag{5}
$$
the first ray has a free stretch for **every**
$Z$. In fact exclude (3) and $|X-Y|\le\eta$,
with Euclidean distance here. In a direction
of maximum displacement each step then has
at least $\eta/(2aM_0)-2$ bonds. Choose two
middle steps with parameters approaching
$2/5$ and $3/5$. If both meet the other ray
in a bond, the corresponding two division
points on the real segment from $Y$ to $X$
are within $C\eta$ of the segment from $Y'$
to $Z$, by the path error of Rays §2.
For $Y'=Z$ no such bond is present. Otherwise
the orthogonal components relative to the
affine line through $Y',Z$ are affine functions
of the parameter. The two parameters differ
by at least $1/10$ eventually. Extrapolating
to both ends bounds the distances of $Y$
and $X$ from this line by $C'\eta$.

It follows that the distance of $X$ from
the **fixed** line through $Y,Y'$ is at
most $C''\eta$. For example, resolving the
vectors from $Y'$ into that variable line
and its orthogonal space gives
$$
 |(X-Y')\wedge(Y-Y')|
       \le C'\eta\big(|X-Y'|+|Y-Y'|\big).
$$
Divide by the fixed nonzero $|Y-Y'|$.
The fine volume of the resulting tube is
bounded by $C(\eta+a)^3$ by Rays §2.
This proves (5). In particular a reciprocal
pair counted by Endpoint (1) permits the
extra factor (5), by summing $Z$ at fixed
$X$ using just its one witness on the first
ray. The bound includes opposite directions.

## 3. Two paths from the same anchor

Suppose now $Y=Y'$ and the two endpoints
are within $C_1D_*$ bonds of each other in
maximum distance for a fixed $C_1$. This
includes the two-cycle of Endpoint: on
each ray the distance in the one-norm from
the common rounded anchor is the elapsed
path length. If $X$ is within $10D_*$
bonds of a vertex on the path to $Z$, its
one-distance to that vertex is at most
$40D_*$. The reverse proximity gives the
same bound on the difference of the path
lengths. Hence that vertex is at most
$80D_*$ steps from $Z$ and $C_1=120$
suffices. The lift condition on the box
allows the ordinary distances here.

Except on a set of $X$ of volume at most
$$
                         C(1+y)^C a^{1/2},                         \tag{6}
$$
either there is a free stretch, or both
transports have a common prefix whose last
$D_*$ bonds are clear of all the fixed
walks. After this prefix just one terminal
straight piece of at most $C_1D_*$ bonds
remains, possibly empty.

First require **every** displacement from
$Y$ to $X$ to exceed
$100(1+C_1)aM_0D_*$ in absolute value,
at cost $C(1+C_1)aM_0D_*$. Both rays then
have long runs on each axis with identical
signs. Exclude any meeting of a line of
the first ray with a parallel fixed line
from the list in §1, except for the first
axis in the very first step. For $k\ge2$
all three coefficients in (2) are at least
$1/M_0$, so the total exceptional volume
is at most $C(1+y)^C M_0^2(aM_0)^3$.
For $k=1$, $\mu>1$, at least one coefficient
is $1/M_0$, giving total exceptional volume
at most $C(1+y)^C M_0(aM_0)$. This proves
the stated volume allowance.

A transverse line of a step cannot match
the other ray at a **different** step. In
any transverse coordinate the change at
one step is larger than
$100(1+C_1)aD_*-2a$, and the other endpoint
shifts a corresponding division point by at
most $C_1aD_*+2a$. A mismatch at the same
step therefore gives a free stretch on the
first path. The first axis in the very first
step always has the same line in both paths.
If all lines agree, the rounded values of
the first three coordinates at every completed
step coincide, by examining the later axes
of that step. The rounded fourth coordinate
agrees at all division points except possibly
the final one, by the first axis of the next
step. Hence the paths are identical up to
the shorter terminal point and have the
claimed prefix and residual piece.

For a pair of adjoints use one fundamental
Haar variable on the last common stretch of
this prefix by Source §2. The residual piece
is beyond that stretch, and the fixed walks
do not read it through the prefix. In an
orthonormal color frame the two adjoint
entries average to the two color metrics
divided by three, by Cells (6). All earlier
common rotations cancel by orthogonality.
No condition on other readings of those
earlier rotations was needed. The remaining
short product is in its original direction,
with the prescribed spin transitions.
All comparisons by Source here assume its
bounded microscopic coordinates and windows,
as in Endpoint §2. No assertion of Haar
independence of an entire array of short
tick products has been used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
