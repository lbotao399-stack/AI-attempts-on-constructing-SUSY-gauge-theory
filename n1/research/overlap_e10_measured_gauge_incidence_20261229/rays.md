# Adding the fixed-anchor fermion rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

The finite-turn condition in Extra
can be relaxed on the original rays.
Here the added incidence can be
on the **interior** of a ray. We
give the rule because a product of
masks over its increasing number of
turns would not have the required
uniform derivative bounds.

## 1. An optional larger measured domain

Use the ray inputs and fixed anchors of
[Ray contacts §1](../overlap_adjoint_20261205/overlap_breaking_rays_contacts_dec28.md).
Use [Extra §1](extra.md) on all other
inputs. An unpaired ray still uses the
usual cut at its site. For two contracted
rays at the same anchor keep the exact
identity contraction, with its spin and
other factors. Every other pair containing
a ray has zero comparison connector.
Use its actual contraction with the
local-site and extra-path masks, if any,
from Extra §1. Call the unpaired rays
and the rays of the latter mismatched
pairs active. This includes an ordinary
half pair with a different partner.
The square correction and birth agree
with Ray contacts.

Write $\Gamma$ for the image in the
period of the actual fine walk of
one active ray, in physical coordinates.
At the fixed event level let $\rho>0$
be a fixed small multiple of $a_q$ and
less than a tenth of the period. Use
a nonnegative smooth mollifier $\psi_\rho$
of mass one, supported within distance
$\rho/4$ of zero. For every active ray
and every final microscopic position $x$
multiply the resulting test by
$$
      L_\Gamma(x)=1-
        \left(\psi_\rho*
          {\bf1}_{\{\operatorname{dist}(\,\cdot\,,\Gamma)
                                     \le 3\rho/2\}}\right)(x).
                                                                    \tag{1}
$$
Use the periodic maximum distance.
This is zero within $\rho$ of the ray,
one beyond $2\rho$, and its derivatives
of order $k$ are bounded by $C_k\rho^{-k}$
for $k\ge1$. This follows by differentiating
the mollifier. The estimate has no factor
counting turns. There are only finitely
many rays in a coefficient. As before
put these factors before differences on
the resulting test. This is an incidence
of the **whole ray** with a position.
It is not the endpoint rule alone.

**Claim.** The proposition of Extra and
[Output (1)](output.md) hold with these
additional rays.

## 2. Retained readings after the ray comparison

First fix the placements of all active rays.
In the smooth box expansion one can use
physical boxes of diameter $<\rho/16$.
Keep only those boxes where (1) does
not vanish identically on the relevant
support, retaining a margin $\rho/2$
also for the shifted arguments. Equivalently
first take a tensor expansion in the
physical variables of the product of
these cutoffs and the other tests on
each enlarged box. Its seminorms are
bounded independently of the ray sites.
The Fourier coefficients can be treated
as deterministic functions of these
fixed placements. They do not depend
on the sites of the remaining summed
local unpaired columns.

We need the following refinement of
[Transport §§2–4](../overlap_adjoint_20261205/overlap_breaking_rays_graph_dec28.md).
In its reduction to polynomially many
straight readings, the additional
readings can all be kept away from
the microscopic supports. Here and
below this is a fixed physical gap,
which can be smaller than the
original margin.

1. After the common subdivision consider
   each nonaxial representative of the
   external $W$. If it has a point at
   distance greater than $\rho/8$
   from the union of active rays, use
   the unused-stretch argument of
   [Graph §3](../overlap_adjoint_20261205/overlap_microscopic_marks_graph_dec26.md)
   there. Indeed a subinterval of fixed
   positive length, with constants
   depending on the fixed geometry and
   $\rho$, stays at distance at least
   $\rho/16$ for large $N$. This uses
   the uniform tick approximation to
   the fixed segment. Take the subinterval
   shorter if necessary, away from its
   ends and the finitely many intersections
   with other fixed representatives. One
   may use a finite subdivision into
   intervals smaller than a fixed
   fraction of this margin to make
   these choices uniform. Collinear
   overlaps were split first. There are
   only polynomially many straight lines
   in $y$ to avoid in the other prescribed
   data, against order $a^{-1/4}$ distinct
   transverse lines there. The result
   is the original remaining marginal
   times one independent Haar variable
   for the full representative, to
   arbitrary power accuracy. With no
   active rays do this for all nonaxial
   representatives.
2. All remaining nonaxial representatives
   are within $\rho/4$ of the active
   rays throughout for large $N$. This
   includes their endpoint tick corrections.
   Use Transport (2) on these variables.
   Its proof takes the group argument
   on a single common interval with
   each active monotone path using it
   once, inversely or not at all.
   It only requires avoiding the other
   protected **straight** readings,
   with a polynomial number of runs,
   and the other nonaxial representatives.
   Expand the projected finite space
   there. The new monotone arguments
   are the remaining nonaxial tick
   paths and the active rays. Hence
   **all** of them, including the
   short connectors introduced here,
   have the required gap.
3. Now apply Transport §3 and
   [Layers §3](../overlap_adjoint_20261205/overlap_breaking_rays_layers_dec28.md)
   with all the earlier straight
   products protected, including the
   original nested runs and genuine
   extras. For the original protected
   readings keep their whole products.
   The added straight readings and
   singleton links in the reduction
   come only from the monotone paths.
   Indeed in a gap with a protected
   run the additional interval is
   just the straight portion traversed
   by the monotone path. The remaining
   leaves read portions of these paths
   or their individual bonds. Every
   new end and turn is therefore at
   the required gap. Splits for
   classifying overlaps do not expose
   the other through vertices of an
   old product.

All errors use the absolute expansion
of Trees §2 with the power increased for
the fixed high weights. In the layer
replacement use also the group cost
of Layers §2. The number of original
coordinates, chain windows, face
factors and first-step windows remains
bounded per term. The errors are the
ones of Transport §4 with different
fixed polynomial costs, since all
new slot lengths are fixed. The
straight products on the main term
are evaluated by a bounded function,
with no sum over the matrix indices
of every cut.

The proof of Extra §2 applies with
the additional straight runs of item 3
treated as active. Their number can
be polynomial in $y$ there. The argument
marks a polynomial number of exceptional
cells, and uses only polynomial window
counts and sizes in Release. An
increased polynomial threshold in
item 1 of Extra §2 can accommodate all
these runs. A bounded Borel function
of all of them is allowed by the
window argument. The new readings need
no additional mask factors. Their gaps
came from (1). The local unpaired sums
use Extra §3, with exactly the same
independence of the active-site
choices from those sums.

## 3. Counts and comparison

Use the root and endpoint tests of
Ray contacts §2 on the original
variables **before** the reductions
in §2 here. All deterministic
restrictions above can be imposed
at fixed path positions. A tensor
coefficient of (1) is just a
uniformly bounded additional weight
at those positions. It is not a
new witness for an exposed end.
Keep the true polynomial times
$M_0=\lceil a^{-1/4}\rceil$ bound
on the number of turns. The power
from a deletion with no incoming
arrow is then $3/8$, and a cycle
of length $b\ge2$ keeps $(b+1)/4$,
as in Ray contacts (2). The power
$1/4$ after losses follows also with
the rows here, using §2 at the
restricted positions.

With no unpaired terms, remove the
ordinary fine half entries first by
their extra $a$. For a remaining
mismatched ray pair use Ray contacts
§3 before Extra §4 on the other
scalar pairs. The unused portion of
one adjoint gives zero to arbitrary
power, with the other assignments
fixed. The exceptional fine volume
is at most $C(1+y)^C a^{9/4}$.
Against a tree the site envelope
therefore costs at most
$C(1+y)^C a^{9/8}$ before the
subpower loss of Release. All other
pairings permit at least this bound
on their mismatched sites. The
comparison on this pair is zero,
so (1) multiplies only the discarded
term, without requiring a new limit
of a site sum on the comparison side.
Identical anchors have no active
ray in their identity contractions.
Consequently the remaining scalar
terms are exactly those in Extra §4
with these numerical entries adjoined.
Use the empty-list argument of Small
with Ray contacts (1) for the choice
of discrete measured factor.
This proves the claim. In particular
the larger domain preserves the
ordered-sum check of Output §3.
