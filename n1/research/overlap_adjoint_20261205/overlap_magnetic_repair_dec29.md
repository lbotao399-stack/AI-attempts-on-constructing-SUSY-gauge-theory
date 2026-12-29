# The projective magnetic lift with a fixed ordered frame net

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, C16–C17 and Xu U14–U16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input 953e1c88](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/953e1c88fb66a36c0d3bf277df2e40d42eef8581).
[Lean proof and replay](MagneticRepair/README.md).

Use [November §118.1, pp. 943–947](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(manuscript blob `693327be07b624cd7c98344da10f6c6bab533fbb`),
with the $SU(2)$ fundamental operator distance in
[Repair §1](overlap_occupied_repair_dec24.md)
(blob `675aca93ccc4f06c717cfcd21657901feff34368`).
Fix the list below on both A and P **before** the stationary fit.
For this choice the original first passing rule gives covariant repaired
links at fixed site frames under every magnetic change of lift. The
interior single-site flip in the [counterexample](../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/D01/U14-U15-literal-absolute-net-internal-center-covariance-counterexample-dec30.md)
is outside the group used here.

## 1. Which signs occur

Let $n$ be the period. At a lifted site $p(x)$ of a determining
window write $k_i(x)=\lfloor p_i(x)/n\rfloor$ for the winding in
coordinate $i$, numbered from zero as in
[CoverSeam](MagneticGrid/CoverSeam.lean). Negative coordinates use
the same floor. Write $\gamma$ for the fundamental deck matrices.
For a translation by $n l$ the original cocycle gives
$$
 \gamma(l)\gamma(k)=(-1)^{l_0 k_1}\gamma(k+l).
$$
Lift the single physical site frame $g(x)$ to
$\widehat g(x)=g(x)\gamma(k(x))^{-1}$. Thus
$$
 \widehat g'(x)=(-1)^{l_0 k_1(x)}\widehat g(x)\gamma(l)^{-1}.
$$
For a lifted fundamental link $U_{xy}$ use the endpoint gauge action
$(g\cdot U)_{xy}=g(x)U_{xy}g(y)^{-1}$. Translation conjugates
$U_{xy}$ by $\gamma(l)$. The gauged input
$W=\widehat g\cdot U$ therefore changes to
$$
 W'_{xy}=(-1)^{z(x)+z(y)}W_{xy},\qquad
 z(x)=l_0 k_1(x)\pmod 2.                                      \tag{1}
$$
These are true links in the cover. In the absorbed representative
array the double crossing carries the additional central factor of
[plaquette_conversion](MagneticGrid/CoverSeam.lean).

In the reference coordinates of a $d$-cell of integer widths $w_i$,
each physical coordinate is constant or $b\pm x_i$ for a single
cell coordinate $i$. Charge conjugation fixes the central sign.
Consequently $z$ is constant or depends on one coordinate. On the
vertex set $\prod_{\substack{i\\\mathrm{cell\ axes}}}\{0,\ldots,w_i\}$
take all functions $t$ to $\mathbb Z/2$ satisfying, on each
positive $i$-bond $xy$,
$$
 t(x)+t(y)=t(x_i e_i)+t(y_i e_i),                              \tag{2}
$$
where $e_i$ is the $i$-th coordinate direction. These functions
form a finite additive group and include every sign in (1).
For a transverse bond the two sums of a one-coordinate function
are both zero. For a longitudinal bond the coordinates in the two
evaluations coincide.

## 2. The order and the ties

For $q=4C_0$ use one representative of each inhabited
[SphereCover](MagneticGrid/SphereCover.lean) cell, and identity for
an empty cell. Enumerate all assignments of these representatives
to the vertices. For a frame $F$ the assignment in its cells has
squared error at every site at most
$$
 \frac{15}{q^2}=\frac{15}{16C_0^2}<\frac1{C_0^2}.
$$
Replace each assignment $F$ by the **contiguous** list of
$(-1)^t F$ for all $t$ satisfying (2), in a fixed order. These
choices are independent of the two link inputs. The zero function
preserves the net property. Repetitions may be kept.

Retain the original assigned bonds if the whole original cell
admits a fit of accuracy $1/C_0$. In the failure branch test this
fixed list on the already processed boundary at radius
$r=(K+2)/C_0<1$. A fit of accuracy $K/C_0$ gives a successful
candidate since replacing its two endpoint frames costs at most
$2/C_0$. Section 3 gives this fit for the prescribed subdivision.
Both retention and passing test the fundamental chord
$$
 \|W_{xy}-F(x)^{-1}F(y)\|=\|F(x)W_{xy}-F(y)\|.
$$
The first is a compact projection of a closed set. Each fixed
candidate test is closed. The first successful selection, with
identity on exhaustion, is Borel.

In the changed input the test of $(-1)^tF$ has exactly the
original truth value for $(-1)^{z+t}F$. Translation by $z$
permutes (2) within each block. Thus the first block with a
success is unchanged. To recover the literal first index, read
these transported truth values in the **destination order**.
This recovers the failures as well as the passing candidate.
There is no assertion that the first index is invariant.

For $d\ge2$ take any two successful candidates in this block
on the same input. Opposite link signs on a boundary bond would
give, for a unitary link $V$,
$$
 2=\|V-(-V)\|\le 2r<2.
$$
Each bond in (2) on the coordinate axis is itself a boundary
bond, since another coordinate vanishes. Hence equality of link
signs holds on every assigned bond by (2). In particular the first
changed candidate gives the same links as the transported first
original candidate. Reverse bonds follow by inversion. For $d=0$
the fit is empty. For $d=1$ the ordered link product from the
initial vertex is an exact original fit. Neither enters this
failure branch.

The retention test is invariant by simultaneous sign change of
the original links and the fitting frame. Induct through the cell
visits with original and current arrays kept separately. Previously
processed boundary links acquire precisely (1), so the same argument
applies to the next cell. Undoing the lifted frames gives
$$
 (U_*')_{xy}=\gamma(l)(U_*)_{xy}\gamma(l)^{-1}.                  \tag{3}
$$
The proof uses no change of the input coordinates to choose the
list. In particular it needs no component tree or long-component
switch. A sign supported at one strictly interior site changes
an incident edge while fixing the parallel axis edge, violating (2).

## 3. Boundary feasibility with constants independent of the period

Here is a discrete proof of the extension step in Repair §1. Use
the width bound $C_0\le w_i\le B_0 C_0$ of November p. 944.
On the boundary vertices of a $j$-face, $1\le j\le3$, suppose
a ratio of frames changes by at most $A/C_0$ on each boundary
edge, with $A\ge0$. Its chord Lipschitz constant in the maximum
coordinate distance is at most $D/C_0$ with $D=3A+2$.
Indeed two vertices on a common facet can be joined there by
coordinate moves. For facets with distinct fixed axes first set
the second fixed coordinate while staying in the first facet,
then finish in the second. Each changed coordinate is traversed
once, with total length at most three times the maximum distance.
For opposite facets the distance is at least $C_0$, and the chord
is at most two. This also treats the endpoints for $j=1$.

Identify a unitary with its first row in four real coordinates,
using [row_distance](MagneticGrid/SphereChord.lean). Every unit
row $(u,v)$ gives the matrix with second row $(-\bar v,\bar u)$.
Choose an integer $q>6(8B_0D+2)^2$. Consider the $q^3$ possible
poles in $S^3$ with first three real coordinates
$$
 \left(\frac{i}{2q},\frac{j'}{2q},\frac{k}{2q}\right),
 \qquad 0\le i,j',k<q ,
$$
and fourth coordinate the positive square root making the norm
one. The poles are separated by at least $1/(2q)$. On each of
at most six facets, bin each free coordinate $x$ by
$\lfloor 8Dq x/C_0\rfloor$. There are at most two free
coordinates. The total number of bins is at most
$$
 6(8B_0Dq+1)^2<q^3 .
$$
Images in a single bin have diameter at most $1/(8q)$.
If every pole were within $1/(8q)$ of some boundary image,
two distinct poles would be within $3/(8q)$, a contradiction.

Left multiply by the inverse of a missed pole. Write a rotated
row as $(x_0,\mathbf x)$, with $\mathbf x\in\mathbb R^3$.
Since $2(1-x_0)\ge (8q)^{-2}$, set $M=128q^2$. Each component
of $\mathbf x/(1-x_0)$ has Lipschitz constant at most
$(M+M^2)D/C_0$ by subtraction of the two fractions.
For each such component $f$ extend to every vertex $x$ by
$$
 \min_{\substack{y\\\mathrm{boundary\ vertices}}}
 \left(f(y)+(M+M^2)D\|x-y\|_\infty/C_0\right).
$$
The triangle inequality preserves the Lipschitz constant and
the term $y=x$ gives the prescribed boundary value there.
For the inverse projection
$$
 \Phi(s)=\frac{(\|s\|^2-1,2s)}{1+\|s\|^2},\qquad
 \|\Phi(s)-\Phi(t)\|^2=
 \frac{4\|s-t\|^2}{(1+\|s\|^2)(1+\|t\|^2)} .
$$
Undo the rotation. The extended ratio thus changes on one
edge by at most $4(M+M^2)D/C_0$. Denote the numerator by
$K''(A)$, using the least integer $q$ above. All choices of
constants precede the link draw. The missed pole is used only
to prove existence of a boundary fit.

To glue the processed faces of a $d$-cell, let $R/C_0$ bound
every processed face fit, starting with $R=1$. Prescribe identity
frames on vertices. If the current glued boundary frame is $G$
with accuracy $K'/C_0$ and a face has fit $F$, then on an
already glued edge
$$
 \begin{aligned}
 \|G(x)F(x)^{-1}-G(y)F(y)^{-1}\|
 &=\|G(x)W_{xy}(F(x)W_{xy})^{-1}-G(y)F(y)^{-1}\|\\
 &\le (K'+R)/C_0 .
 \end{aligned}
$$
Extend this ratio, then multiply $F$ on the left by its extension.
The new frame agrees on the entire boundary of that face. Its
edge error is at most $(R+K''(K'+R))/C_0$. The subdivisions on
p. 944 put all intersections of distinct relative interiors'
closures on processed faces. Thus the extensions glue there.
Start at $K'=0$ and replace
$$
 K'\ \longleftarrow\ \max\{K',R+K''(K'+R)\}
$$
once per dimension $1,\ldots,d-1$, simultaneously for the faces
of that dimension. Take $K=K'$ for the test on the $d$-cell.
The selected candidate has error at most $(K+2)/C_0$ on the
inherited boundary and zero on the new bonds. In a retained cell
the original fit restricted to every assigned lower cell forces
retention there, so all its links are unchanged. Replace $R$ by
$\max\{R,1,K+2\}$ after the pass. This induction ends at $d=4$.
No filling of a three-dimensional boundary in a four-cell occurs.

Each elementary square lies in one such closure. Subtract the
product of the four corresponding pure links, which is identity.
Unitarity, inversion and telescoping bound its chord by $4R/C_0$.
For the specified $\eta>0$ choose $C_0>\max\{R,4R/\eta\}$ after
the finite recursion. For the retention threshold one may take
$$
 t_{\rm rep}=\frac{1}{3B_0 C_0^2}.
$$
Indeed appending one bond to the coordinate-ordered path from the
lowest corner requires at most $3B_0C_0$ exchanges with subsequent
directions to put the path in order. Each exchange costs at most
$t_{\rm rep}$ in a window of that plaquette cap. The ordered path
products give the original fit with error at most $1/C_0$.

## 4. A single instruction record

Use the site frames, colors, marks and priorities of (118.4) and
[the complete step](../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/B7/XuGap/ActualStationaryCompleteRepairRead944.lean).
At fixed raw output, colors and marks, right translation by
$\gamma(k(x))^{-1}$ at each distinct physical site is an invertible
Borel map preserving product Haar. For the deterministic repaired
array $U_*(g)$ and an integrable complete read $J$, this gives
$$
 \int J(\widehat g,U_*(\widehat g))\,dg
  =\int J(g,U_*(g))\,dg .                                       \tag{4}
$$
The other operands of $J$ are held in this display. Use the same
site variable in every incident test, including all failed tests.
In [actual_read](MagneticRepair/NetJoint.lean) the winding can
depend on the raw output, colors and marks. The ordered cell list
can also depend on the priorities. The inner priority integral is
carried intact, followed by both finite weighted sums and the
original complete raw read. Integrability of a particular interacting
observable is a separate obligation. Equation (4) pulls back a
frame-dependent operand along with the repair.

For a local output take a lift of its entire determining neighborhood,
with period larger than twice the determination radius. Overlapping
evaluations on the cover use translated copies of the same cells
and site draws. Each visit on a translated determining list satisfies
(3). Hence the output descends to the twisted representative array
even when the union of the neighborhoods winds. The list adds no
geometric queries. The instruction independence in Lemma 118.2 uses
the original law on separated sets, with no factorization of the
interacting gauge weight. Gauge changes $U\mapsto h\cdot U$,
$g\mapsto gh^{-1}$ leave the input to the entire ordered procedure
fixed.

The Lean list induction takes the forward assigned bonds and
the explicit boundary feasibility and radius conditions of §3.
The geometric subdivision, §3's extension argument, and reduction
to determining neighborhoods are written arguments. The formal
square estimate uses four edges with a common fit. The formal
measure identity is on the complete read, with no independent
Haar draw at an intermediate visit.

This pre-fit choice supplies a local magnetic repair convention.
It gives no equality between two different pre-existing numerical
A fits. For the distinct old-fit problem see the
[effective-frame construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e2626ba0/n1/research/mass_gap_effective_frame_guarded_kinetic_raw_likelihood_sources_20261230/D01/U14-U15-actual-old-A-repair-law-center-orbit-symmetrization-dec30.md).
The integrated source estimates on the selected A/P history, the
[unmarked and switched comparisons](overlap_magnetic_comparison_dec29.md)
and the [physical mass-gap obligations](../mass_gap_formal_20261227/COMPLETION.md)
remain separate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
