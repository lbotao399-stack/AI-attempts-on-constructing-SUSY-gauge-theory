# The short symmetries with a single antiperiodic direction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16, C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [inherited](overlap_occupied_inherited_dec24.md) through
**b934cf13fd2dada38a3671e9b5cc8bedf1384e72**,
[rotation §1](overlap_occupied_rotation_dec24.md) and
[November §§117–120](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
We specify the representative of the array used in
the kinetic readings. It matters that all tori have
equal sides. A permutation exchanging space and time
does not preserve the thermal character.

## 1. Path signs before integration

Work first at real couplings and wave. Perform the
same local operations on paths for any choice of
periodic or antiperiodic signs on the four axes.
Here the numerical parameters already chosen from
the physical calculation, including scalar kinetic
shifts, are held fixed. Only the physical sign choice
will be required to satisfy the two finite-frequency
conditions. The following rules are enough.

* The elementary free convolution, inverses and
  projected kernels use the same covering-lattice
  coefficients with the sign of each path. For
  the auxiliary column use the common signs at
  the fine and coarse roots. For a difference of
  transports use the same lifted endpoints before
  subtracting. The retained rows are constructed
  on the periodic box and inserted as in stationary
  §5. All decisions about the gauge field, including
  real frames and all window data, are independent
  of the spin signs.
* Keep in every support the spin paths of every
  surviving term, including internal contractions
  and word reductions. If a path occurs inside
  a bounded group of paths, keep its whole read
  region. At the bare cutoff in rotation §2 each
  grouped block lives on a fixed injective
  neighborhood. Its radial extension depends
  on the norm and hence is unchanged by the common
  endpoint sign. The displacement clipping in
  integrand §2 likewise respects it. Project the
  whole retained support when passing to parent
  cells, with all projected paths kept.
* The transformation laws are for tensors with
  given site and path data. Sum internal spin
  and color indices in those tensors. Coordinate
  orderings of equal-site letters and sends of
  individual slots are counting devices. They
  do not select a chart, a mask or an ordering
  of spatial axes. In each sign choice ordinary
  gauge covariance uses the full representations
  on the slots. In particular sign changes of a
  local spin trivialization act only on the
  slots left at its boundary: in a contraction
  the two sign factors there square to one.

Here are details that justify using symmetric
expansions of the one-particle kernels even on a
pair with a change of rank. The Fock transformation
of rotation §1, with the phase fixing the plus
wedge, intertwines the two transfers on arbitrary
words by stationary §2 and rectangular (2).
The graph and scalar on an admitted pair are
uniquely specified by the output wedge and the
coefficient at the filled line. For an arbitrary
additional word the output coefficients in
$$
  \bigwedge\big(\ker H\oplus\overline{\operatorname{ran}H}\big)
$$
are unique as well. Indeed on the undisplaced
wedge they are its orthogonal excitation basis,
and multiplication by the displacement exponential
is invertible in that exterior algebra. It commutes
with the open letters. Thus the one-letter ends
and the two-letter constant coefficient, obtained
by removing the same scalar and displacement
from each image, have the required transformation
laws. In the order reversal of particle and hole
the ordered contractions use both $M$ and $1-M$
of rectangular (7). Likewise the charged projection
of a whole change in rotation (2) commutes with
the transformations since its selection is invariant
under charge reversal.

In the dressed **canonical comparisons** of rotation
§§1, 3 take each number-preserving generator in the
centered form
$$
                d\Gamma(C)-\tfrac12\operatorname{Tr}C .
$$
Keep the diagonal scalar with its original path reads.
On admitted arguments the summed trace vanishes by
$C=(1-P)G P$. On individual terms or extended fields
a reversal maps $d\Gamma(C)$ to
$\overline{\operatorname{Tr}C}-d\Gamma(R C^\dagger R^\dagger)$,
so the centered generator transforms exactly into the
centered generator with matrix $-R C^\dagger R^\dagger$.
Use the kernel averages on these generators before
taking differences, also on the extended arguments.
The additional scalar is bounded in the same diagonal
hit sums, cancels off the changed reads, and commutes
in every conjugation. In the formal *output* algebra
particle and hole generators anticommute without a
scalar term. These statements apply
also to the real wave: the centered degree is
preserved by the exchanges. Indeed a plus hole
goes to a minus particle and conversely.

For a local expansion lacking a symmetric choice
of paths, average the transformed **kernel**
expansions using these identities and transforming
the spin signs along with the axes. For a scalar
logarithm average its additive trace expansions
as in mixed §2. For a graph or end use the map
between the actual site slots, already projected
at the output. On the admitted arguments every
averaged kernel has its original value. Use the
same average as the bounded extension where
the argument is no longer admitted. Each such
operation has fixed arity; the weighted bounds
change by at most fixed representation constants
per kernel, already permitted in the choices
of $L,h$. A separate rotation for each finite
kernel label in a linear sum is an expansion of
that kernel. There is no common random spatial
orientation coupling distant components.
The covariant antisymmetric reduction of rotation
§4 may be made before or after transforming the
canonical letters.

For charge conjugation use the antiunitary
$u\mapsto J_{\rm spin}\bar u$ in the real adjoint
basis. Group conjugate contour pieces on the
same path supports. The quaternionic matrices,
paired wedges, comparison rotations, real column,
and ordered canonical operations have the stated
reality, and the gauge weights and probabilities
are real. Gauge integration and the expansion
of the even logarithm preserve it. In particular
a scalar term grouped with these tensor conventions
is real. Under an improper signed permutation
it transforms by conjugation, hence as an
ordinary scalar. The pointwise argument for
a regular output uses that no independent
coarse repair remains on its support: every
read of the repaired field there uses the
unaltered links, including through derivatives.
A new tag can affect a selection on that support
only through a tested change. Include its whole
fixed neighborhood before deciding that there
is no change. Near actual flags retain the tag
and the complete change tests. Integration over
the fine tags uses their simultaneous transformation
law and a common restriction on overlaps.

## 2. Passing to short lifts

For a current support with $n_b(X)<m_L$, the
ball cover and side condition give an injective
box about the anchor containing the whole support
and its one-time flag reads. Its diameter can
be bounded by $2(2b+1)m_L+4$ in maximum
distance. Choose the side margin also for the
rectangles of generated §2 and inherited §4.
On the box choose the sign frame of one lift.
In this frame every recorded internal sign
cancels, every endpoint receives precisely its
frame sign, and no closed path winds. To check
the assertion across steps, a fine nearest-neighbor
path projects to a path of zero or unit parent
steps. The lift of the parent map is equivariant
for a fine period translated to one coarse period.
Thus a winding fine walk would project to a winding
walk. A coarse trivialization on the parent box
pulls back to a trivialization on all its fine
cells. This argument applies also to the regions
and to evaluations of earlier flagged coefficients
within an output with no flag. Their recorded
support is projected in its entirety. It does
not require that each ancestor had short cover.

There are operations which replace old supports
by a different family. We specify why those do
not insert a directional spin dependence into
a short term.

1. The subtracted flat scalar of a trace is
   taken **summand by summand** with its original
   signs. Only a global scalar normalization
   retains a summed thermal constant free of
   its support. A rooted graph expansion can
   use the zero free graph on the cover, with
   grouping differences of equal displacement
   as in components §3. Use this choice.
2. The alignment of inherited (5) uses the
   lifted short input $k$ with its frame signs
   removed. Both the full numerical completion
   and the negative tail are formed on the
   cover with that same input. For output
   displacements in its box restore only the
   actual endpoint signs. The short part
   subtracted to compute the tail agrees
   there with the original flat terms. Thus
   the added and subtracted numbers agree,
   and neither is computed using a sum of
   different thermal winding phases. The
   gauge-only conversions of §15 use no
   spin paths. The polarizations of generated
   §3 are estimates of the actual local terms;
   they require no unrecorded thermal
   replacement in the density.
3. A short scalar value or affine Hessian is
   formed on its original lift. The kinetic
   insertions below use scalar coefficients,
   fixed equivariant stencils with lifted paths
   and the signs of their slot endpoints.
   Copies on larger supports retain those
   paths. Every correction of an indicator
   retains the union of all tested supports.
   These operations preserve the assertion
   also for later steps, even if the real
   number specifying an insertion was chosen
   on the physical mesh.

Use signed images for all geometric tests,
assignment rules and priority laws, and transform
each whole additive identity, including the
compensations, when a path convention requires
averaging. The gauges and summed path prescriptions
in Part I have precisely this covariance. The
same is true of the auxiliary choices in repair.
The initial array of startup has these properties
by the same recorded support argument and the
bare sign expansion. Induction now gives full
signed-axis covariance on the short **lifted**
sums. Translations on arbitrary supports still
use the torus spin action. Nothing here asserts
a rotation of one fixed thermal box into itself
when the time axis moves.

## 3. The two short readings

At zero gauge field write $k(d)$ for the short
two-leg coefficient in particle–hole order,
at displacement $d$ on the lift from the first
site. The two types must be opposite by charge
zero modulo four. At a given step let $P_M(p)$
be its free band on that lattice. Use
$$
 P_{<}(p)=(1-P_M(p))
       \left(\sum_{\substack{d\\\mathrm{displacements}}}
                 e^{\mathrm i p\cdot d} k(d)\right)P_M(p).
$$
Each entry commutes in color with the constant
adjoint action, so is a spin matrix times the
color identity, by irreducibility. At zero
$P_M(0)=P_-$, and the four matrices
$T_\mu=(\mathrm i/2)P_+\gamma_\mu P_-$
form a complex basis of the two-by-two block
from minus to plus. Indeed their Hilbert–Schmidt
products are $\tfrac12\delta_{\mu\nu}$ by the
Euclidean Clifford trace. Proper signed
permutations act on them by the vector
representation. No constant vector is invariant
under pair sign flips. Hence
$$
                 P_{<}(0)=0,\qquad
         \partial_\mu P_{<}(0)=T_\mu\otimes J_{<}.                  \tag{1}
$$
For the derivative, differentiating the two
projection identities at the zero value puts
it in that same block. Pair flips eliminate
off-diagonal vector coefficients, and proper
permutations with compensating flips equate
the four diagonal ones. Here $J_{<}$ denotes
a scalar times the color identity, identified
with that scalar in the wave reading.
Quaternionic reality relates $p$ to $-p$.
It sends $T_\mu$ to $-T_\mu$ and the derivative
to its negative, so $J_{<}$ is real.

For a scalar regular coefficient the first
derivative at identity is zero by color
invariance. Gauge covariance then kills
gradients against any second argument of
the Hessian. On the lift a curl-free affine
potential is the gradient of a quadratic
site polynomial, with the linear adjustment
for forward differences. It can be extended
on the tested sites to a periodic site
function. The affine Hessian therefore factors
through the constant curls, as in (15.7).
After summing at a fixed translated anchor,
the real bilinear form is a multiple of the
given color metric. In the plane labels
reflections eliminate any distinct pair by
flipping an axis occurring in exactly one of
them. Permutations equate the six diagonal
entries. This proves that a single real
scalar fixes the short gauge response as well.
For complex input lines use the complex linear
extensions of these two real readings. The
linear identities just proved continue to
hold on those lines.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
