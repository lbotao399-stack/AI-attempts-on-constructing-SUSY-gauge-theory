# A local criterion for preserving the integer

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` ·
XuGap U1.U04, U1.U08 and U1.U10 · 30 December 2026 UTC.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author.
Input [`77716e569`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/77716e5691abaab7f3819a5102a703f2797b8aa9).
Directory `n1/research/mass_gap_u10_local_index_transport_20261230`.

The missing step addressed here is the coverage problem in
[the current metric argument, §§2–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source70_20261230/U10/u10-actual-current-retained-physical-weak-metric-thermal-mark-and-summable-local-native-rank-event-receiver-dec30.md).
Intermediate raw links can fail admission, and the positive
metric being estimated omits some rows. We ask **which estimates
on the remaining rows and the omitted rows would suffice**.
The theorem below is deterministic. The application keeps its
probability estimates explicit.

## Units and data

Consider a flat four-torus of side $D>100$ with equal lattice
spacing $h$, in local length units. The ratio $D/h$ is an
integer. In the application one unit is $R$ native lattice
spacings and $h=1/R$. Work with periodic fundamental $SU(2)$
links. Write $p=(v,I)$ for a positive plaquette, anchored at its
lower corner $v$ with orientation $I=(i,j)$, $i<j$. Put

$$
 r_p=\|1-U_p\|_{\rm op},\qquad
 \frac12r_p^2=1-\frac12\operatorname{Tr}_{\bf 2} U_p .
$$

Fix a constant $A<9\pi^2/5$. Suppose there are **nonnegative**
arrays $a_p,b_p$ such that, in every axis cube $Q$ of side ten
in these units, counting anchors in the cube,

$$
 \begin{aligned}
 r_p&\le a_p+b_p,\\
 \frac12\sum_{p\in Q} a_p^2&\le A,\qquad
 h^2\sum_{p\in Q} b_p\le e .
 \end{aligned}\tag{1}
$$

Use $h,e\to0$, uniformly in the side and location. The arrays
can depend on the links. For example, for a threshold $t$,
a bound on $t\sum_{\rm omitted}r_p$ gives the last bound
provided $tR^2\to\infty$. It need not give a small bound on
$\sum_{\rm omitted}r_p^2$.

An allowed preliminary change $U\mapsto V$ imposes (1) on
$V$ and asks on the same cubes for

$$
 h^3\sum_{\text{positive edges in }Q}\|U_e-V_e\|_{\rm op}=o(1).
 \tag{2}
$$

It leaves the resulting comparison of the transports unchanged.
If a bare field is to supply the initial topological integer, the
bare hypothesis below applies to that field itself.

## Comparing the transports

Give the two-dimensional fundamental space one copy at every
point of the torus. A lattice system transports between points
by first mapping each point to the lower vertex of its mesh
cell and using the coordinate polygon between those vertices.
For each short pair use a fixed order of axes in one direction
and its reverse for the inverse. For definiteness pick the forward
direction by the first nonzero coordinate of the short displacement
of the **continuous** endpoints, in a common local lift. Take the
identity between coincident vertices. Use the convention that
$T(u,v)$ maps the fiber at $v$ to the fiber at $u$.
Thus $T(v,u)=T(u,v)^*$. All cubes, balls and paths used for
the construction are small compared with the side.

Say two systems are close when, after **one** measurable
identification of their frames over the torus, in every unit
cube $Q$,

$$
 \int_{Q\times Q}\|T(u,v)-T'(u,v)\|_{\rm op}\,du\,dv=o(1).
 \tag{3}
$$

This is uniform over the cubes. An identification can be any
pointwise $SU(2)$ gauge transformation. Units can differ by
a factor in $[1/2,2]$, with both systems expressed on the same
physical torus. In (3) take cubes in the larger unit, or
assume it for both units. The subsequent proof uses (3) only
on much smaller cubes. [Transports](transports.md) proves (3)
for the link changes and block comparisons used here.

## Theorem

For sufficiently small $h,e$ the data in (1) determine an
integer $I$ with the following properties. All sufficiently-small
thresholds in this statement may depend on the strict margin in
$A$.

1. **Stability.** Two sequences satisfying (1) and (3) have
   $I=I'$ eventually. This includes changing the arrays,
   the preliminary comparison of (2) and the auxiliary
   choices in the construction. The estimates are uniform
   even if the number of unit cubes grows without bound.
2. **Bound.** $|I|\le C_A D^4$. No microscopic factor
   $h^{-4}$ occurs.
3. **Initial value.** Suppose the links satisfy the original
   admission bound $r_p\le1/120$ and (1) with $a_p=r_p$,
   $b_p=0$. Then $I$ is the fundamental Chern integer of
   the original cubical connection. In the setup of the
   [overlap index proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/cubical_index_action.md),
   $\nu=\pm4 I$, with the one fixed orientation sign.
   The four antiperiodic fermion seams leave the contractible
   plaquette estimates and the degree unchanged.

Each assertion about sequences has its usual uniform meaning.
For example, failure of a common smallness threshold for the
first comparison would give a sequence with both mesh sizes,
both errors and (3) tending to zero but different integers.
No estimate on the rate of convergence of a gauge kernel
enters this assertion.

## Proof guide

* [Projection](projection.md) constructs a quaternionic line
  from suitably localized transports. A small average triangle
  error gives a spectral gap. Moving the radius can then be
  done by a homotopy.
* [Compactness](compactness.md) shows that **on a single
  bounded patch** the data have smooth comparison connections
  with the same limiting transports. Their curvature action
  is controlled by the square term in (1), with the cubical
  factor $10/9$. This is where the different norm on the bad
  plaquettes is used.
* [Shells](shells.md) gives two local facts. Small energy on
  a shell permits an interior filling with arbitrarily small
  action. For a smooth comparison connection with action
  strictly below $2\pi^2$, replacing the inner bundle by
  the averaged projection cannot lose an integer in this
  operation.
* [Stability](stability.md) covers the exceptional regions by
  disjoint balls and compares two choices using a second,
  larger cover. Local relative degrees suffice. There is no
  need to glue local gauge choices on a growing set of overlaps.

The topological argument is a written proof. The cubical
interpolation and bare index identification are imported
from the pinned construction. No Wilson sign index is assigned
to an inadmissible field. The intermediate integer is the
second Chern number of a bundle constructed for the comparison.
