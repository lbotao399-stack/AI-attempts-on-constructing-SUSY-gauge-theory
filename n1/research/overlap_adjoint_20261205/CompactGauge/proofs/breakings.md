# Repeated bare breakings at the intermediate masses

## All three parts of the insertion

Use [the elementary sequence, norm and polynomial](endpoints.md),
including the lower endpoint $m=\alpha^{-1/8}$. The physical bare
mass there diverges. Use both spin chiralities and any fixed list
of [local, differentiated and current vertices](products.md).
The action and all tags have the same mass. Per kinetic orbit
the extra insertion is $a^{-1/2}B_x/g_0$. Combining the two
[bare identities](ward.md) gives the exact polynomial with the
gauge force interpreted against its density,

$$
 B_x=-\partial_\mu S_\mu(x)
 -\gamma_\mu E_\mu(x)\cdot\lambda_x
 +2G_x\cdot(D_m\lambda)_x
 -\frac{g_0^2}4\gamma_\mu\lambda_x\cdot
         [\lambda^T C(\mathcal X_\mu(x)D_m)\lambda] .
$$

In this display repeated Euclidean directions use the given
orthonormal metric. The derivatives on the first term are
centered in lattice steps. The second includes both orientations
and the convolution. The last retains the derivative of the
overlap sign, including its $1-m$. There is no reconstruction
of the original fermion. The central cubic is zero.

## A contraction rule without moving curvature arguments

The following local choice reduces the number of proximity
subtractions needed on these tests. Work on **labeled slots**.
Use the simultaneous prescription of products.md on the spectators.
Independently expand the following operation before the final
field integral.

* The eligible pairs are those incident on a breaking and a
  different vertex. They include field pairs between breakings,
  mixed equation hits, and field pairs to other vertices. Internal
  contractions of a cubic stay in its Berezin integral.
* On a chosen matching $L$ of eligible pairs put the polynomial
  covariance of endpoints.md on each field edge and the actual
  delta and $-C^{-1}$ in equation-first field order on a mixed
  edge. On a breaking touched by these edges use the sign polynomial
  through $\lceil\alpha^2\rceil$ and its marked derivative, with
  all force and clover factors unchanged. Move pairs to the front
  with the exterior sign. Keep powers and the order of unpaired
  slots. On unused spectator slots apply products.md, with completeness
  of a mixed differentiated vertex always referring to the original
  labeled list. Keep the original equation self-correction on every
  remaining equation list.
* For a submatching $F$ let $I(F)$ be one if every breaking
  touched by it has exactly three mixed hits and no other edge,
  and zero otherwise. In particular $I(\varnothing)=1$.
  Multiply the matching term by the integer

$$
       \sum_{\substack{F\subseteq L\\\mathrm{submatchings}}}
                 (-1)^{|L|-|F|}I(F).
$$

The empty term is the complete unmodified product beside the
prescribed spectators. The other terms are local contacts at
its external contractions. For example a single external edge
has coefficient minus one. On a complete cubic hit the third
order matching has coefficient zero because its empty and
complete subsets cancel. Its partial matchings are still present.
No approximation to a gauge-field probability enters a contact.
There is no Taylor operation on any breaking, equation or elementary
ordinary argument in this extra rule. Below we also prove the
one-breaking elementary estimate **before** these extra contacts.

To check the cancellation, finish the remaining exact equation hits,
then the field pairings. For estimates replace each untouched
breaking kernel by the same local polynomial and each residual
contraction by the polynomial covariance. At total fixed order
the error is bounded by

$$
 C e^{C\alpha}\alpha^D e^{-c\alpha^2}
               \|h\|_\infty\|\Phi\|_{C^M}.
$$

Indeed physical powers and site counts have the first cost, log
collar factors have polynomial moments by [gluing.md](gluing.md)
and [neutral.md](neutral.md), and differentiated kernels have the
summable tail of endpoints.md. The rule is a sum of actual
polynomials before this estimate. In particular every one-hit cubic
retains the remaining two-row minor, with the three alternating
signs. For a final pairing write $G$ for all its eligible edges.
The spectator multiplier after summing spectator submatchings is
independent of which eligible edges were selected: the eventual
spectator field edges and complete mixed vertices are the same,
and all subset operators refer to the original labels. This can
also be implemented as one subset inversion on the union of both
lists. Each factor has the same ordered sign after completion.
Thus the eligible multiplier becomes exactly

$$
 \sum_{\substack{L\subseteq G,\ F\subseteq L\\\mathrm{submatchings}}}
 (-1)^{|L|-|F|}I(F)=I(G).
$$

Every odd breaking has an external edge at completion. A field
pair between two breakings, a partly hit cubic, a linear hit,
an internal cubic pair followed by a hit and every other
incomplete assignment are therefore accounted for by the
contacts. This argument uses the finite range of a **covariance
approximation** at this mass. It is not a subtraction of the
expectation of a word or a prescription at critical mass.

Labels and the slot-decreasing inverse of products.md give the
same composition rule for any overlapping sets of allowed edges.
The indicator and its subset inverse factor over disjoint breaking
stars on disjoint arguments. Every new edge joins sites at distance
at most $C(\alpha^5+H)$ in fine steps. Jet coefficients of the
spectators have their previous ranges. Thus at separation the
rule restricts to each group, and every elementary kernel acts at
the original gauge arguments and prescribed exterior paths.
Inversion composes the changes on shared labels and preserves
conjugation and adjoint order.

## Bound on the retained cubic sector

Only assignments with three equation hits per breaking remain,
giving $a^{-1/2+9/2}g_0/4=a^4 g_0/4$ at each such vertex.
The marked kernel, summed over its two remaining displacement
indices, is bounded by the exponential envelope of endpoints.md.
The other factors there are matrices of norm at most one up
to fixed spin constants. Choose the breaking anchors and offsets
first. Remaining spectator field components gain $a\alpha^D$
by products.md, treating every assigned path as fixed, using
the placement estimate for semisimple endpoints and the moment
bound for central ones. If every remaining slot is hit, all
differentiated vertices after their jets have bounded sums.
For remaining transported clovers use Schwarz and the doubled
moment of the unmodified clover smears in endpoints.md. This
bound is uniform at fixed breaking and differentiated anchors:
after separate test expansion the extra coefficients are bounded
by the link-independent summable envelope. There is no power
of $\alpha$ multiplying the leading cubic cost.

Consequently for $r\ge1$ the extended word with $k$ equations
and $Q$ nonbreaking gluino slots has bound

$$
 \left(C g^r\mathbf1_{\{k=Q+3r\}}+C a\alpha^D\right)
                 \|h\|_\infty\|\Phi\|_{C^M},
 \qquad g=\max_o g_o .
$$

This is uniform over the joint test ball of endpoints.md. The
unextended word equals this remainder minus the displayed
nonempty contact terms. All powers of the physical rows have
been retained.

## One breaking without any extra contact

Take just equations and elementary ordinary rows with a terminal
reading. Keep only the original equation self-correction. At a
breaking let $q$ equations hit and $p$ ordinary partners remain
after a possible internal pair. Then $p+q=1$ or $3$. The common
anchor weight after these contractions is

$$
             a^{-1/2+3q/2+5p/2}.
$$

For $p+q=3$ the exponent is $4+p$, giving the previous $O(g)$
when $p=0$ and a positive extra power otherwise. Remaining
ordinary pairs on the short kernel cost $C a\alpha^D$ per pair.
Other mixed hits cancel identical paths. When $p+q=1$ the
exponent is one or two. There is exactly one moving color
transport within $C\alpha^5$ of the anchor after the local
kernel replacement. With any residual ordinary pairs the
semisimple placement estimate against their fixed paths costs
at most $C b\alpha^D$ positions, which suffices because of the
extra ordinary power. We give the stronger estimate with no
such pair and arbitrary terminal $h$.

For a semisimple endpoint farther than $100P$ from grid vertices,
omit the last two runs temporarily. The first four form a
rooted tree, since the predecessor decrements the last nonzero
coordinate in their order. Include the neighboring positive
grid edges as leaves. For total depth $l$ of the endpoint,
cut the tree path between depths $l-10P$ and $l-8P$, choosing
a straight run avoiding the finite turns, local balls and
branch ends. Every continuing grid product using the cut runs
beyond depth $l+8P$ or ends within $30P$ of the endpoint,
the latter excluded. On all continuing branches take intervals
between depths $l+4P,l+8P$. No omitted tail of length at most
$2P$ reaches either band. The cuts can be staggered across
the bounded list. Replace by Haar using neutral.md, absorbing
the incoming product in each outgoing one. The sole remaining
semisimple adjoint is killed. This includes a point on the
interior of a grid line. Near a grid vertex only polynomially
many positions remain. The result is $O(a\alpha^D)$ for this
case also.

For a central endpoint all transports are just component
matrices. Average the continuous central part of $h$ away on
private intervals missing the finite insertions. At fixed
component and correction the other spin and simple factors
are independent of the central links. The force expectation
is zero by Haar differentiation, and each central clover
mean is bounded by $C/(g_T N^2)$ after the harmonic sum by
[neutral.md](neutral.md). Local kernel sums cost a fixed
polynomial. The worst free position power is $a^{-3}$, absorbed
by $N^{-2}=32^2a^4$. The same argument works with residual
ordinary rows. This proves the vanishing bound even with the
original subtraction alone, including the surplus of one
equation. There is no division by a conditional fermion
integral at a singular field.

