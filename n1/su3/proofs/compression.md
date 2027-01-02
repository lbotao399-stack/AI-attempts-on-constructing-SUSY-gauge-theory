# Replacing a separated group by one insertion

OpenAI Codex, 2027-01-01. For the threshold calculation
use [cluster §§1–2](cluster.md), [energy §1](energy.md)
and [the grouping argument §§3–4](../../research/overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md).
We need products with **all** open graphs, including
those with no contraction. We give the estimates for the
second integration, retaining the octet packing and its
original conditions on exceptional arguments.

## 1. One root for a product

Take an interior level $l$ of short §1, $M=m_l=M_{0,l}$.
Fix tops, a bounded number $k$ of distinct single fields
in the coordinates $I_l$ of inversion §3 (allow the full
representatives before quotient), and smooth profiles
in units $a_l$ with center in a fixed multiple of $a_l$
of a site $o$. Repetitions use distinct positions and
sources. Require scaled support radii bounded by $B$
and separations $\ge1/B$, with $2\le B\le M^\gamma$,
$\gamma$ sufficiently small. Use norms through the order
in short §1 bounded by $B^b$ for fixed $b$. Below we
also allow the supports to extend to distance $B$ from
$o$. Take the output shape $\psi$ of integral one,
fixed up to bounded translations and signed axes, with
unit-scale compact support. A fixed finite number of
derivatives on the **inputs** is included in their tops.
The output order $w$ has the parity of the list, in
half-integer units. Constants $C$ on $B^C$ depend on
these fixed orders. For $B$ bounded the constants may
depend on the shape bounds.

Use first the actual array representation on the torus.
Use $E,K$ for the regular exponent and exceptional packing
of startup and components. At $l$, combine every occurrence
from this group alone, including its numerical part, into
one marked coefficient per nonempty sublist $S$. Retain
the original variables on terms already meeting another
group. For clarity the rule in the presence of arbitrarily
many groups at this level is as follows.

* For regular entries take the coefficient on $S$ of
  the exponential of the group-only entries, a signed
  partition sum. Keep the union of the actual supports
  of the factors. Use just this sum in the new exponent.
* In a packing, collect **all** its exceptional entries
  belonging to this group alone when there is at least
  one, and include also one term from the regular sum
  on the remaining positions of $S$, using 1 for none.
  Give this collection support the union including $o$.
  Keep all original disjointness tests on exceptional
  entries and regular vanishing conditions. Join the
  collections and remaining exceptional entries where
  their new supports intersect. Use their connected
  products as the new packing, the specified flag sets
  being united, with at most one collection per group
  in a product. In particular a regular support in the
  collection can intersect other supports. It retains
  its old vanishing test.
* A full $S$ carries the ordered monomial $\zeta$ of its
  group. Each proper $S$ carries its old monomial times
  the **same** extra even variable $\tau$, $\tau^2=0$,
  for that group. Apply the linear functional $1,\tau
  \mapsto1,1$ after all later steps.

Indeed each old packing has a unique collection for each
represented group. Its regular factor is assigned just
once, to that collection or to the separate regular sum
if there was no collection. Connected components now
have disjoint supports. Conversely expand each component
and restore the old packing. Two separate group-only
outputs for the same group cannot occur, by the extra
variable or by repetition. This proves equality of the
entire density, before any fermion evaluation, including
the signs since entries with their sources are even.
For a lone group its full output therefore runs **linearly**
below $l$. A mixed term can never lose one of its groups.

The total rooted norms at $l$ of these outputs are
$\le P_l^C B^C$. Indeed the traversal in short (1) has
$E_s=c M_{l,s}^{19/20}/(B b_l)$, so its unsuppressed
range has $M_{l,s}\le (B b_l)^C$. Linear costs through
this range are bounded by its square times a fixed
constant by the ratio choices, with at most $k-1$
branchings, absorbing the level counts in the same
polynomial. Singleton numbers yet to be subtracted
are bounded by summing their remaining extractions by
the linear bound of short §2. Root all outputs at $o$
as in cluster §1. When $B$ grows, joining $o$ to a remote
support could cost an exponential in $B$. We use here
and below the following restriction on that version.
The distance in scaled units of every profile from $o$
is at most $C b_l$, **or** the label is a singleton with
its entire support within that distance. For larger
displacements we change the level instead. Thus a bounded
number of cover balls joins each separate rooted entry.
A regular support is not enlarged by this bookkeeping.
A core consisting of the regular supports and $o$, of
cover $n$, can meet additional unmarked exceptional
entries. Summing these disjoint entries costs at most
$\exp(C n b_l^4 e^{-cS_l^2})$ by components. They must
meet the core since all old exceptional entries are
disjoint. Spend a spare unit of cover. Products use the
absolute product bound of extension §2. This proves the
asserted cost, with spare cover obtained by the last
step into $l$. Use only the value norm on exceptional
entries.

## 2. The reading and its limit

Subtract one field with the output shape, normalized at
$l$ in the coordinates of wick (5) on $V_{\le w}$, and
one number. Choose its vector $d$ by (1)–(2) of cluster
for the full group with zero forcing. There
$w\ge5$ can be replaced by any output order at or above
the lowest weight. The proof uses only the complementary
order $w+1$, the same finite jet lifts and the triangular
inverse through $w$. Below the lowest weight by one
step, use just the linear bound at the lowest weight,
without a lift or a field. For either parity this gives,
with $R$ from cluster (2) and $\theta=w+3/4$,
\[
    |d|\le P_l^C R^w B^C,\qquad
    |G_s|\le P_l^C R^w B^C M_{s,l}^{-\theta}\quad(s\le l).       \tag{1}
\]
Here $G$ is the nonscalar difference. Subtract from the
full coefficient precisely the number cancelling all
remaining scalar extractions on this group alone.
It costs the same up to a fixed power of $P_l$, by
(1) and summation. Operationally the correcting field
already occurs at the cutoff on the full monomial with
minus sign. Its mixed contributions above $l$ therefore
remain ordinary mixed entries. The scalar on the full
monomial may be removed last. All within-group contacts
between distinct positions were absent by separation.
Singleton scalar corrections are retained. Passing to
limits of finite coefficients for each fixed layout
is possible by boundedness, in the order of whole §3.

For fixed shapes with bounded $B$ the output tends in
these coordinates to
\[
       \mu_\psi^{-1}(\tau_{\le w}^{\,0}),                          \tag{2}
\]
where $\mu_\psi$ is cluster (3) and $\tau^0$ is the
free Wick product with every unpaired letter Taylor
expanded at $o$, ignoring the number. Indeed use the
window of wick §§3–4 at $T=l+2K$. At $l$ the norm
error replacing each marked subset by its flat entry
is bounded by $P_l^C(\epsilon_l+L^{-K/20})$ by the
regular and exceptional estimates there, also for
the finitely many products here. Singleton subtractions
from below $l$ give the same error by Wick ordering
and the tail $P_l^C L^{-29K/10}$. Reframing the regular
monomials at $o$ costs $P_l^C t_l$ by their linear
ball estimate. In the flat calculation the exponential
partitions are the moments of the conditional Gaussian
and projected fermion maps. Hence the result of merging
and running to $l'$ of cluster (2) is the direct flat
transfer of the original product. Wick ordering leaves
the **full** intersite contractions at $T$ and transfers
all free ends by the composed open maps. The separated
octet kernels and their fixed derivatives have the
estimates of wick (2)–(4). Thus applying the finite
reading at $l'$ gives $S\operatorname{diag}(R^{-v})
\tau_{\le w}^{\,0}$ up to $o(R^{-2w})$, by the alias
and Taylor calculation in cluster (3). In particular
the uncontracted graph has coefficient one. The same
calculation applies to the correcting field with
$\mu_\psi d$. Initially (1) allows growth $P_l^C R^w$
on $d$. In this argument one may use any fixed inverse
power of $R$ for the window errors since $\log R\le
2 Z_l^{7/2}$, $-\log\epsilon_l=Z_l^4$ and $K\ge Z_l^5$.
After inversion at $l'$ the difference is bounded by
$P_l^C R^{-3/4}(1+|d|)$, using the propagation estimate
of cluster (1) with the **actual** input norm
$P_l^C(1+|d|)$. Absorption proves (2). For centered
inputs expand on subsets. Each individual scaled mean
is $O(P_l^C M^{-14/5})$ by short (2), so the same
limit follows. Moving the expansion point by a bounded
amount translates the polynomial tests, giving (2)
at the new point.

## 3. Uniform bound on separated remainders

Let $X$ denote the product minus its single field and
number above. Allow many such groups of different scales
$l$ with $m_l\ge\delta^{-4}$, and ordinary smooth fixed
fields. Require the support regions including assigned
roots and output balls mutually separated by
$\delta\le\delta_0$. The absolute value of the torus
expectation is bounded by $e^{Cd^4}$ times a product,
the cost per ordinary label as in energy (1) and per $X$
\[
              C_\eta\delta^{-K_1} B^C M^{-w-5/8+\eta}.             \tag{3}
\]
Any fixed small $\eta>0$ works. Constants are uniform
in the number of groups. Here $d$ in the exponential
is the side of the torus.

To check this estimate, start the small-radius regime
at $s_0$ of energy §1, $m_{s_0}\le C\delta^{-3}$.
For this group use radius $\rho M_{l,s}^{-D}$ on each
original variable above the merging step, where
$\rho=c_* (P_l R B)^{-D'}$ and $D,D'$ are large
fixed constants in that order. Include its actual
correction with full source. At and below merging
use the following weights down to $s_0$,
\[
 \rho^k M_{s,l}^{\theta-1/8}\quad(\zeta),\qquad
 \rho^{|S|}\quad(\tau\eta_S),\qquad
 \rho M^{\theta}\quad(\text{each remaining original variable}).
\]
Use products of these weights, distinguishing the three
origins even for identical old monomials. The last
variables occur only in mixed entries. The group-only
sums times the step cost $p_s$ are uniformly small.
Above merging this follows from short §2 and §1,
choosing $D$ above the growth powers, and using
$p_s\le C P_l^C M_{l,s}^{1/4}$. Below use (1) and the
ordinary decay $M_{s,l}^{-29/10}$ on proper parts.
The packing count near one root is $C(1+n)^4$ on
cover $n$ by energy §1. This uses the separation of
the actual regions, even with many different scales.

For $j\ge2$ groups the traversal costs
$c(j-1)m_s^{9/20}$. The step bound of density §2
on the mixed sum now has this exponent, with weight
change $\le L^{Cj}$ in ordinary steps. At a change of
variables the ratio costs at most $m_s^{Cj}$, since
the changed groups have $l=s$. Reserve extra traversal
before the change. In the new connected packing products
the sum over collections at a hit, with the new weights,
is small by §1 and the choice of $\rho$. Unmarked hits
have the bound of §1, old mixed hits have the reserved
exponential and other single-group hits have their
unchanged small bound. Sum on spanning trees by the
absolute tree bound of components, spending one further
cover exponent on the output. A union joining $j$
groups still pays the traversal since its supports
contain the assigned roots of its collections and the
actual support or descendant of every other group.
These bounds yield $C e^{-c' m_s^{9/20}}$ for the
mixed sum by the same induction as energy §1. The
finite extra cover at the change step is furnished
by the preceding integration, including when a new
change is made at the very next level.

Below $s_0$ reduce all radii there by $m_{s_0}^{-10}$
and freeze them. The estimate $u_s\le L^2 u_{s+1}$
and the scalar summation of energy §1 apply. Indeed
restoring final weights on mixed numbers above $s_0$
costs at most $m_s^{Cj}$, paid by traversal. The
full one-group numbers cancel exactly. Proper numbers
cost at most one per subset with their weights by
§1 and linear decay. This costs $C$ per group.
For each full recovered coefficient the possibilities
are the full monomial, a single proper output and its
missing variables, or all remaining original variables.
There are at most $2^k$ possibilities, each with final
weight at least
$(m_{s_0}^{-10}\rho)^k M_{s_0,l}^{w+5/8}$.
Since $(P_l R)^C\le C_\eta M^\eta$ this proves (3).
Limits use fixed torus and fixed number of groups first.

As in energy §2, (3) gives the product of the same
costs times a constant per occupied half-unit cell
in four-space, with margins $\delta$ at the faces.
Other cells containing fixed data use their own
fixed costs. Choose $o$ on the actual grid and
transport every finite coefficient on reflected
images. Reflection of the unmarked transfer and
of the finite rooted readings gives the same choices
there, or take the reflected equations directly.
Take the root before the period limit. One can fix
any finite number of layouts needed together by
subsequence. All estimates are independent of this
choice. In particular a lone group against fixed
separated tests has error (3) without the $\delta$
loss and with its exact mean removed. To put arbitrary
fixed exterior tests in cells one can first split
them on smaller boxes, or fill a single sufficiently
large allowed cell as in density §2 with fixed gaps.
