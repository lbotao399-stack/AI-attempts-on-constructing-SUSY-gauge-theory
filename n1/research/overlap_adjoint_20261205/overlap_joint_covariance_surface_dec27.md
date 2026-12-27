# Compact center changes on the fitted joint source distributions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.

* [Spin declaration §§2, 4–5](../../milestones/overlap_spin_1_12.md)
  **9e1dfdac39a5b1a1a4a06d1c171c24ad33790848**.
* [Compact center surfaces, both sections](four_space_center_surfaces.md)
  **9074d76da1b1626eeeea8346bf2be0b8ad9de9d7**.
* [Center collar and index, claim](nonabelian_center_index.md)
  **2d17682fdcb527df320e3797973cdd1b4a13802c**.
* [Original trajectory §§1–4, (1)–(2)](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Alignment §§1–2](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Graph §§1–4, (1)](overlap_joint_covariance_graph_dec27.md)
  **94b7a370eb5b569bb98d6f5b590e25df6b9037e5**.
* [Polygon geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Motion §§1–4, (1)–(3)](overlap_joint_covariance_motion_dec27.md)
  **2abc5d845f10834a53ddbcb38f20336ddba59775**.
* [Evaluation §§1–4, (1)–(4)](overlap_joint_covariance_evaluation_dec27.md)
  **b05723c06ecd352845b0eed53e1d945ec387f16e**.
* [Microscopic gauge tests §§1–4](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.

## 1. Response on the actual regulator

Keep Selection and the three physical conditions
of the original trajectory, with the common
bare end of Alignment. Use only **exact**
center backgrounds with compact representatives
on the lift. This calculation transfers the
response of Compact center surfaces to this
fitted spin and coupling and to the joint
coefficients of Volume (3).

Fix a compact cubical three-chain $S$ in
four-space modulo two with vertices in the
common nested physical grids. Its boundary
is the prescribed compact two-cycle.
Subdivide at spacing $a$ in the interior
of the period and use the common half-cell
displacement of Compact center surfaces
to the dual cells. Write $\lambda_e$ for
the parity of the intersections of the
primal bond $e$ with that chain and $B$
for its binary plaquette coboundary. On
an oriented plaquette $p$ and its ordered
product $U_p$,
$$
   B_p=\sum_{\substack{e\in\partial p\\\mathrm{boundary\ bonds}}}
                      \lambda_e\pmod2,\qquad
   U'_e=(-1)^{\lambda_e}U_e,\qquad
   (-1)^{B_p}U'_p=U_p,\qquad
              \operatorname{Ad}U'_e=\operatorname{Ad}U_e .         \tag{1}
$$
Here $U$ are the fundamental periodic
links. Orientations are retained in the
product even though the sign is its own
inverse. The complete compact weight in
the background is the weight of Center
collar on the corrected plaquettes in
(1), including its collar.

This is an involutive, probability-Haar
preserving change of link variables.
The Wilson kernel of the adjoint field
including all spin signs is identical
under it. Its sign, overlap, every
projection onto a kernel and the
Berezin orientation stay the same.
The actual link-dependent exterior
polynomial with unchanged gluino
arguments is identical term by term.
Thus at each finite regulator with the
chain present,
$$
                   \mathcal Z(B)=\mathcal Z(0) .                    \tag{2}
$$
There is no extra sum over backgrounds.
All saturated coefficients are included
in this change of variables, even on
a stratum where the vacuum coefficient
vanishes.

Specify the response of the observations.
Use the lift $(-1)^{\lambda_e}U'_e$ for
background-neutral local readings, their
subtractions and the conditional integration
kernels. In particular every fundamental
face used to read local field strength
is $(-1)^{B_p}U'_p$. Transport in the
adjoint can always use $U'_e$ itself.
This is the change of variables of the
**whole** prescribed experiment, including
the history, with the same scalar fit.
A raw fundamental path observation, on
the other hand, reads the product of the
$U'_e$. Its response is
$$
      U'(\gamma_a)=
       (-1)^{\langle\lambda,\gamma_a\rangle}U(\gamma_a) ,           \tag{3}
$$
where the pairing sums $\lambda_e$ modulo
two over the actual traversals of the
fine path $\gamma_a$. A gauge average
of a background-neutral stencil uses the
lift above. If its positive-width arguments
are to be read as raw fundamentals, use
(3) on that finite graph. These conventions
agree on contractible loops in a patch
missing the background plaquettes.
Invariance of an adjoint gauge argument
alone does not justify leaving a bare
fundamental clover unchanged on a
background plaquette.

This neutral prescription is independent
of the compact filling up to gauge.
With the same boundary, two dual fillings
on a sufficiently large lift differ by
the boundary of a finite mod-two four-chain,
since a containing cubical box has zero
third homology. Its dual site cochain
has coboundary the difference of the bond
cochains. The two lifts are related by
this center-valued site transformation.
The covariant kernels with their joint
arguments transform by their endpoint
rules, and the tested invariant readings
agree. No choice of a noncompact flat
center holonomy on the torus has been
made.

## 2. Retaining full graph tests

Take finitely many raw fundamental products
on the named graph, disjoint in the limit
from $\partial S$. They include actual
positive-width grid links and polygons
and all their common occurrences. Use
a common lift at positive margin. When
a fixed graph is further subdivided one
can work with all exposed vertices.
Where the rounding convention produces
two layers at one point, retain the
two vertices and any extra interval
as in Graph §1.

Each closed walk $\gamma$ of this graph
obeys, eventually,
$$
   \langle\lambda,\gamma_a\rangle
        =\operatorname{link}_2(\gamma,\partial S) .                 \tag{4}
$$
The right hand side is the mod-two
intersection of a transverse representative
with the filling. To verify (4) also on
the present realization, a tick path of
Polygon geometry §1 admits a homotopy
to the segment in its vanishing tube.
Each run and the connector at a tick
are in a ball of radius $C(a+\eta)$
about the corresponding tick or endpoint,
where $\eta=1/\lceil a^{-1/4}\rceil$.
Contract each such piece to its straight
segment in that ball, moving rounded
vertices to the physical ones, in common
at every occurrence. For a long axial
grid edge use straight interpolation of
its endpoints. An extra short tie interval
contracts to the corresponding point.
The boundary moves at most a fixed
multiple of $a$. All these homotopies
avoid a collision with the boundary
for the finite list, by compactness.
The lattice intersection uses transverse
bond midpoints. The parity cannot change
under the indicated homotopies by the
mod-two boundary formula of Compact
center surfaces. This proves (4) even
for repeated, retraced or self-intersecting
walks. In particular it works without
requiring the polygon to be transverse
to the interior of $S$ initially.

For **open** products retain (3) without
any extra change of endpoint frames.
We prove that this sign too is eventually
fixed, including at endpoints in $S$
outside $\partial S$. This is needed for
a Borel array reading both a raw product
and a lifted product with the same ends.

For each endpoint in the physical lift
choose a nearby point with all coordinates
away from the finitely many coordinate
levels of the faces of $S$. The whole
small coordinate box of this move must
miss $\partial S$. Join the actual primal
endpoint to the nearest primal representative
of the new point by consecutive axial runs
in a fixed order. The parity of this
connector is eventually fixed as follows.

* A dual three-face of the displaced
  filling lies in a plane at a grid
  coordinate plus half a fine spacing.
  For a run normal to that plane, check
  whether its two ends straddle the
  plane and the other coordinates lie
  within the three intervals of that
  face, also displaced by half a spacing.
  Use the original finite cubical faces
  before subdivision. The run meets no
  boundary of a dual three-cell at a
  crossing because the other coordinates
  are primal. Subdivision therefore
  counts exactly this intersection.
* Every comparison uses a coordinate
  of one of the two endpoints. Strict
  inequalities stabilize. At equality
  with a fixed face coordinate use the
  actual integer grid layer or the
  rounded polygon layer of Graph §1.
  The offset from the grid is fixed
  by the selection of Fixed limit §1
  and Volume §2. Comparing this integer
  offset with the half-step therefore
  settles every tie. This argument
  applies to a vertex on either layer.

Close the open product through its two
connectors and an axial return path
between the nearby points. On this last
path every fixed coordinate is away from
the face levels. Its crossings therefore
have stable parity and it misses the
boundary. The resulting closed walk
satisfies (4) by exactly the same
homotopy, the extra axial runs using
straight interpolation. Subtracting the
three known parities proves stabilization
of (3). The conclusion does not depend
on which paths were used to prove it.

Write $\epsilon_\gamma$ for the resulting
actual sign. Precompose a bounded Borel
coefficient on raw fundamental arguments
by
$$
               W_\gamma\longmapsto
                    \epsilon_\gamma W_\gamma .                     \tag{5}
$$
In a joint coefficient keep all neutral
arguments fixed, even if an argument of
the original graph occurs both ways.
For instance an array of a raw product
and the lifted product on the same path
is now evaluated at
$(\epsilon_\gamma W_\gamma,W_\gamma)$.
Gauge invariance under a common endpoint
change does not in general permit a
change at just the raw end. The filling
and endpoint convention are part of
an open comparison. If the raw arguments
alone are invariant under center signs
at every endpoint, a spanning forest
change on those arguments is permitted.
It eliminates the signs along the forest,
leaving only (4) on each edge closed by
its tree path. This last simplification
is unnecessary for (5).

## 3. Passage and nontriviality of the action

For the background observable specified
above apply the finite bijection before
the two limits. After the endpoint
convention the new argument is eventually
a **fixed** Borel function of the original
graph. With $F^\epsilon$ the original
word using (5), the resulting equality is
$$
 \boxed{\displaystyle
   \lim_{d\to\infty}\lim_{N\to\infty}
         \omega_{d,N}^{B}(F)
     =\omega_\infty(F^\epsilon).}                                  \tag{6}
$$
Indeed at fixed period use Fixed limit
(1) on the whole coefficient, including
all polynomial marks at the common
retained birth. In the period limit the
lift, graph and signs have the same
description by Volume §§1–3 and the
proof of (4)–(5). Apply that proof to all
the finitely many possible endpoint
patterns at ties. Once the selected
pattern is fixed its signs are fixed.
The estimates of Volume (1)–(4) are
unchanged by the bounded precomposition
on the named graph. Thus joint position
tests and the original row completions
follow too. On the gauge subfamily with
polynomials at microscopic birth one
can instead use Microscopic gauge tests
§§1 and 4, within the scope there.
We have not transferred a microscopic
birth comparison to all elementary rows.

Signs multiply for superposition of two
fillings by (1), descend to subgraphs,
and reverse and subdivide by (3).
The graph evaluation on transported
systems has the same rule if both the
compact surface and the graph are
transported, retaining the endpoint
convention for open paths. Closed walks
retain their linking parity. This last
statement is on the limiting graph labels. A proof
of (6) on the original grids only needs
the cubical prescription of §1.

For example take the rectangular polygon
linking the boundary of the solid in
Compact center surfaces once. Write
$X=\operatorname{tr}_{\mathbf 2}W_\gamma$
for the unnormalized fundamental trace.
Its simple loop transport is Haar by
Fixed limit §3, so $\mathbb E X=0$ and
$\mathbb E X^2=1$ by character
orthogonality. Rule (5) sends $X$ to $-X$.
In the identification by the actual
bijection, the squared distance of these
two graph functions is four in the
probability norm. This distinguishes the
two fundamental readings even though
the Haar law itself is unchanged. A rule
using only the corresponding adjoint
holonomy cannot do so. This norm is
not the reflection norm of a state.

The comparison fixes the angle at zero,
retains the fundamental lifts and makes
no substitution of a quotient gauge
group. It gives no estimate on a torus
background with a nonzero binary period.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
