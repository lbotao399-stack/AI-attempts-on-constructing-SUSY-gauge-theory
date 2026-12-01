# Exact nonlinear one-axis reduction at fixed depth and finite volume

Human operator: Li Botao. AI calculation: ChatGPT GPT-6 Astra Pro,
agent `quartic_full_space_review`. Date: 2026-11-24 (America/Los_Angeles).
Issue #68; Wilson–Majorana route, bounded part of C15.
Inputs: PR #71 at `55abb55d3b08115154a567aa79415c8a65211490`;
PR #53 fixed-depth forest coercivity at
`e27bc520247e9b16d5e4d74d503b0c3f41e6364c`,
`gauge_running/variational_constant_curvature.md`.
Author-side new result requiring independent scope review.

## Statement

Fix a finite depth and a compatible finite periodic torus. For sufficiently
small real terminal amplitude, the full classical minimum on the terminal
one-axis Cartan field equals the minimum near zero of the following scalar
profile functional. Each scalar profile is periodic, the terminal profile is
the prescribed one, and **all physical links of the original problem remain
present in the proof**.

The fine Wilson part, divided by the number of transverse terminal sites, is

\[
 4\,27^j\sum_x
 \left[1-\cos\left(\frac{y_0(x+1)-y_0(x)}2\right)\right].
\]

At transition \(i\), put the three relative path angles exactly as in the
earlier quartic calculation,

\[
 r_l=3y_{i-1}(3X+l)-y_i(X),\qquad l=0,1,2.
\]

The complete direction-2 transition contribution per terminal transverse site
is

\[
 4\,27^{j-i}\sum_X\left[
 \sqrt{
  \left(\frac13\sum_{l=0}^2\cos\frac{r_l}{2}\right)^2+
  \left(\frac13\sum_{l=0}^2\sin\frac{r_l}{2}\right)^2}
 -\frac13\sum_{l=0}^2\cos\frac{r_l}{2}
 \right].
 \tag{1}
\]

Sum (1) over every transition and add the fine Wilson part. This is an exact
finite-amplitude formula in the stated neighborhood, not a quartic truncation.
The size of the neighborhood may depend on depth and volume.

## Constructing the complete gauge history

At every level take direction-2 links
\(\exp(i y_i(x_1)\sigma_3/2)\), direction-0 and direction-3 links equal to
identity, and direction-1 links with a real angle depending only on \(x_1\).
The terminal direction-1 angle is zero.

Every finest plaquette except the 12 plaquette is identity, and the latter has
angle \(y_0(x_1+1)-y_0(x_1)\). The direction-1 angles cause no extra curvature.

Use exactly the original ordered connectors, with coordinate order 0,1,2,3.
For a direction-2 outgoing block, its 81 path products have angles
\(3y_{i-1}(3X+l)\); each \(l\) occurs 27 times. The longitudinal connector
contributions cancel, as do the transverse connector contributions, because
all links commute and all profiles depend only on \(x_1\). This proves (1).

For a direction-1 outgoing block, the angle of a path with offsets
\(r_1,r_2\) is the sum of the three incoming direction-1 link angles starting
at its longitudinal root, plus

\[
 r_2\,[y_{i-1}(3X+r_1)-y_{i-1}(3X+3+r_1)].
 \tag{2}
\]

All incoming direction-1 connector pieces telescope to the same root-to-root
sum, independently of the offsets. Hence the arithmetic path mean is its
common longitudinal phase multiplied by

\[
 \frac19\sum_{r_1,r_2=0}^{2}
 \exp\left(
 \frac{i r_2}{2}
 [y_{i-1}(3X+r_1)-y_{i-1}(3X+3+r_1)]
 \right).
 \tag{3}
\]

Near zero (3) has positive real part. The function \(\arg\) below denotes the
unique real argument in \((-\pi/2,\pi/2)\) there. Choose the sum of the three
incoming direction-1 link angles to be the desired outgoing direction-1 angle
minus twice the argument of (3). Such a choice exists independently in every
longitudinal cell: assign one third of this sum to each of its three links.
Continue backwards from the terminal zero angle.

This construction is periodic. No condition is imposed on the total
longitudinal holonomy of the incoming links; it is an original physical
variable and is used here to satisfy the prescribed terminal block. The
construction does not require a zero sum of the arguments in (3), and it does
not remove a harmonic mode.

The polar part of every direction-1 mean now equals its outgoing link.
Its transition cost is exactly zero. Directions 0 and 3 have identity path
means and zero cost. All these mean matrices are nonzero near the origin.

## Full stationarity, including all color directions

This is not a nonlinear Jensen argument. Take a stationary scalar history for
the displayed functional and its complete gauge lift just constructed.

The first variation of every zero transition vanishes: the exact smooth cost
\(4(a-q)\) is nonnegative and equals zero there. This covers directions
0, 1 and 3, including variations of every incoming and outgoing link occurring
in their words.

For Cartan variations in the remaining direction-2 transitions, the derivative weight of an
individual path depends on the longitudinal offset \(r_1\), on the
longitudinal coarse root, and on the neighboring scalar profiles. It is
independent of all transverse offsets and transverse coarse roots. In the
sum over outgoing coarse roots, initial and terminal connector occurrences
therefore cancel after translating the root by one coarse step in direction 2.
This holds for variations of links in **every** direction, without averaging
or constraining the varied link.

The straight triple pieces leave a derivative only on direction-2 incoming
links. Each such fine link occurs with total multiplicity three and path
weight 1/81. Thus its derivative equals the derivative of the corresponding
scalar transition with respect to its incoming profile entry divided by 27.
The derivative with respect to an outgoing direction-2 link is its scalar
outgoing-profile derivative. These are exactly the transverse multiplicity
factors in the full scalar functional.

The Wilson gradient has only direction-2 entries and agrees there with the
scalar curvature gradient. Its direction-1 derivative cancels between
neighboring transverse plaquettes, since their curvature is independent of
the transverse position. All other plaquettes are identity.

Consequently every Cartan-direction first derivative of the original
four-dimensional action vanishes when the scalar Euler equations hold.

For a link variation perpendicular to the Cartan generator, every first
variation of a Cartan path word has zero Cartan and scalar matrix components.
Its real trace paired with a Cartan Wilson plaquette or a Cartan mean matrix
vanishes. This proves directly that every remaining color-direction
derivative also vanishes. Thus the lifted scalar stationary point is
stationary in the full original gauge history.

## Identification with the full compact minimum

At zero terminal amplitude, the fixed-depth nested-forest coercivity theorem
in the pinned PR #53 source makes the zero history unique on the relative-link
coordinates and gives a strictly positive finite Hessian. Compactness places
all global minimizers for sufficiently small terminal amplitude in its small
coordinate neighborhood. The action is analytic there because every path
mean stays nonzero. The finite-dimensional analytic implicit-function theorem
then gives a unique stationary point in that neighborhood.

The scalar functional has a strictly positive quadratic Hessian with its
terminal profile fixed: zero fine curvature and zero transition means force
each internal constant profile to vanish recursively. Its own implicit
function theorem supplies a unique analytic stationary scalar history.
The complete lift above tends to zero with the terminal amplitude, so it is
the unique full stationary point and therefore the full global minimum in
the stated neighborhood.

Forest gauge fixing is only a change of coordinates on the original compact
fiber. The constructed longitudinal holonomies and all source-field degrees
of freedom are retained.

## Consequences and limits

All one-axis Taylor coefficients of the full classical action can be obtained
from the exact scalar functional, including the minimizing-profile corrections
from sixth order onward. The quartic result of PR #71 is the degree-four
specialization.

At sixth order one must allow the longitudinal links to acquire the nonlinear
phase correction from (3). Evaluating the original straight linear lift at
sixth order would retain spurious positive costs from direction-1 transitions.
The exact lift cancels those costs, and the scalar profile must also receive
its cubic stationary correction.

This result proves neither a depth-uniform analytic neighborhood nor a full
non-Abelian reference matching theorem, nor physical output-to-input
membership. The C15 acceptance criterion remains open.

