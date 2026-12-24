# Simultaneous changes, incoming letters and the connected bound

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input [rotation](overlap_occupied_rotation_dec24.md) through
**1ccd54e480517af0731dedd918137bb7a78ccba8**.
We give the array estimate needed between
[November (119.22) and (119.23)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
In particular a change of the reference projection can create
arbitrarily many letters on a region already carrying an
unbounded number of input monomials. A row bound on a
contraction against a list with repetitions would not suffice.

## 1. Simultaneous changes

Use the compatible pair of [curved transfer](overlap_occupied_curvature_dec24.md)
for the transfer itself. Write $P_0$ for that fine projection,
$P_1$ for the independently chosen one at the same level.
Use the two dressed states
$$
 v_i=e^{-I_i}\exp[d\Gamma(C_i)]\Psi_{P_i},\qquad
 C_i=(1-P_i)G_iP_i .
$$
Assume the common bounded local expansions of rotation §3
for the scalar and the graph on all the single-lattice fields
used here. The projection at the bare level is allowed the
full original support on the $P_1$ side. At subsequent levels
use the common cap in [bands (6)](overlap_occupied_bands_dec24.md).
The stronger pair and small graph bounds concern $P_0$ and
the coarse projection $H$. Denote the number of letters of an
input exterior monomial by $d$. Its evaluation is $E_{P_1}$
of rotation §4, to the **left** of the changes.

Group the changed links into regions $S_j$, including both
endpoints. Join regions if a plaquette contains changes from
both. Assume any additional local parameters change by the
same rule and obey their stated bounds at intermediate fields.
Use any ordering of the regions. Every intermediate plaquette
equals one of the two original plaquettes. Thus its projection
is defined and has the rank congruence of rotation (2).
For the bare case one can use the actual plaquette support
itself, which is preserved by the same argument. Insert the
projected dressed change from rotation (2) for each successive
replacement, with the first change on the right. Calling them
$Q_j$ in order, one obtains the exact identity
$$
 \mathcal C_S E_{P_1}(F)v_1
       =\mathcal C_S E_{P_1}(F)Q_k\cdots Q_1 v_0                    \tag{1}
$$
for every polynomial $F$. Here $\mathcal C_S$ uses the
column $S$ of [rectangular transfer](overlap_occupied_determinant_dec24.md).
The two scalar actions telescope, including their constants.
All projected changes preserve charge modulo four individually.
An average over orders with independent continuous priorities
on the regions preserves (1). A choice of order is fixed for
the following bounds.

For a local term in the difference at $S_j$ record its
intersection with $S_j$ and all its other reads. In particular
record the membership and, when relevant, the priority of
a change at every link inspected by a hybrid field, including
a test returning no change. The value of a local summand on a
hybrid field is computed from the two endpoint fields and those
tests alone. When they are themselves selected by other variables,
include the reads selecting those values. This rule also applies
to terms of a local expansion of $P_1$ in the incoming letters.
Deleting regions whose changes miss every inspected link does
not change the summand. No product rule for independently
sampling two copies of a shared variable is used.

## 2. A bound with two copies of each slot

Use [rectangular (5)–(7)](overlap_occupied_determinant_dec24.md)
on the right of (1), with $B=1+C_0$. Strip just the common
output vector
$$
             e^{-I_0}\lambda\bigwedge(1+Y)\Psi_H .
$$
The remaining expression is an exterior polynomial evaluated
by $E_H$. An open creation is in $\ker H$, and an open
removal uses an argument in $\operatorname{ran} H$.
The free particle and hole variables thus suffice. Keep the
common scalar even when the polynomial has no constant term.

In $F$ discard zero monomials before expansion. Its signed
slots (particle or hole, site, spin and color) are distinct,
including for a product of incoming exterior factors.
In the **entire** ordered product of the changes only, reduce
the raw canonical letters to antisymmetric symbols as in
rotation §4. Equal coordinates of different factors join the
corresponding supports, even if algebraic reduction then
deletes both letters. The remaining comparison slots have
their own distinct signed labels. Every retained slot comes
from one of the original letters. At one coordinate with $q$
occurrences there are at most two resulting terms, the signs
and the scalar $1/2$ included as in rotation §4. For an
absolute bound one can charge $2^q$ and independently allow
each occurrence to be deleted or kept. To specify the
representative of a surviving sign take its first occurrence
at that coordinate. This overcount is uniform in the number
of changes.

The contraction kernels between the two lists are obtained
from $M,1-M$ of rectangular (6)–(7) by putting $1-P_1$ on
incoming particle arguments and $P_1$ on incoming hole
arguments. For two comparison slots take the antisymmetric
part of their ordered contraction. Indeed taking the signed
permutation average, each paired pair has both orders with
equal multiplicity, independently of the orders of the other
pairs. Their transpositions reverse the pairing sign. The
unpaired output letters anticommute. Slots from the first
list precede all the second slots. This proves the rule
also with incoming and comparison slots paired across the
two lists. All these contractions have both weighted
matrix sums bounded by $b_L$ for some finite $b_L$, with
the list label included in the sum. The open sums at any
fixed fine letter are bounded by $s_L\le C L^{-3/2}$.
Use curved transfer §4 and the single-lattice bound on
$P_1,1-P_1$ independent of $L$ at a sufficiently small
rate. These are sums over the complete signed coordinate
space in the two lists. They hold at a positive connected
length rate depending on $L$.

Here is an independent way to encode the absolute majorant.
Use an arbitrary fixed total order of the two lists of
distinct signed labels and direct each contracted pair from
the lesser label to the greater. Each slot receives one
decoration:
* an open kernel term, with the original coarse slot;
* a contracted kernel term specifying the target list and
  the entire signed label of its partner;
* acceptance of a contraction from another label.

The sending slot records the full kernel support, including
the target. Check that all sends reach existing acceptors,
exactly once per acceptor, and obey the order. Thus every
matching has an encoding and every valid encoding has just
one matching. This differs from marking only the site of
a partner. The bound on the matrix sum pays for **all**
choices of target, irrespective of the later validity check.

Charge $h\ge1$ per exterior slot. Relative to $h$ per input
letter and including $h$ per open letter, the three sums
are bounded respectively by $s_L,b_L/(u h^2),u$ for
any $u>0$. The artificial powers of $u$ cancel for a valid
matching. At $u=\sqrt{b_L}/h$ (increase $b_L$ to at least
one) the bound per incoming slot is
$$
                   r_L=s_L+2\sqrt{b_L}/h .                         \tag{2}
$$
After choosing $L$, take $h$ sufficiently large that
$r_L\le C' L^{-3/2}$, with $C'$ independent of $L$.
A raw comparison letter costs at most $2(1+h r_L)$ including
the reduction and deletion allowance. By rotation (3) the
summed bound on the exterior coefficients of (1), with
input coefficient of modulus one, is therefore
$$
                      (h r_L)^d
                \exp\left(C_L h^2\sum_{\substack{j\\
                                  \mathrm{regions}}}|S_j|\right).     \tag{3}
$$
Every kernel keeps its own connected length weight at
a common smaller rate. There is no loss depending on
the maximal multiplicity of a canonical coordinate.

For later use, fixed derivatives through order six on
a common smooth sector preserve (3) with a larger $C_L$
and a prefactor $C_L(1+d)^6$, at a smaller rate.
Indeed only six differentiated open or contracted slots
can lose their bounds (2). For fixed $L,h$ their costs
relative to (2) are bounded. Derivatives on the changes
use the summed simplex bounds of rotation §3, with
polynomials in the total number of regions absorbed by
the last exponential. This statement uses uniformly
bounded link directions. For polynomially growing directions
use the additional support moments in §3 below.
No derivative of a moving sharp sector is asserted.

## 3. From the decorations to connected components

The preceding bound can be used **before** summing shapes
of interacting terms. Use a base support $X$ for each
incoming monomial or region, containing the attached slots,
selection data and changes. Require any additional
selection reads either to be paid in this base support
or to have their own summable attached connected lengths
within the stated kernel bounds. This requirement includes
priority and absence tests. A comparison term and its
decorations are assigned to its own region, even after
coordinate reduction. Each additional path attaches to
the base or to a path already attached to it. A send
touches the receiving support. A deletion keeps its
original support. Thus the nonzero conditions above can
be tested separately on each connected component of the
intersection graph of the decorated supports. For example
a repeated incoming signed slot is a zero condition on
a component because the base supports already meet.
The same holds for a missing acceptor, since any possible
one would meet the sending support. Reducing the comparison
words on separated components commutes with forming their
product: the canonical anticommutators between their raw
letters vanish. In the subsequent Wick sum use the pairing
sign of (1). Reordering disjoint **even** input factors to
group the components costs sign one, and each component
then has even output parity. Consequently the coefficients
of disjoint components multiply in the exterior algebra.
Mixed terms spanning components always have a send or
a shared read and were joined. This argument applies
to factorizable local choices and to a fixed assignment
of the fields. A joint gauge integration still requires
the corresponding local measure decomposition.

Use the connected cover $n_b(X)$ of the manuscript
p. 44, with $b$ in fine units. Let $D$ count all additional
path lengths with multiplicity for the decorated vertex.
If the number of attached paths or connected graphs is
$p$, the enlarged support has a connected cover of size
at most
$$
                         n_b(X)+C p+C D/b .                         \tag{4}
$$
Indeed walk a spanning tree of each attached graph in at
most twice its length and center a new ball every $b$
steps. For the incoming slots one can take $p\le d$
by grouping the entire connected kernel at the slot.
For the changes count one such graph per quadratic or
scalar generator occurrence and its attached decorations.
The factor $e^{C A p}$ for any fixed target exponent $A$
costs a constant per incoming slot and changes only the
constant in the simplex sum. Take $b$ large at fixed $L,A$
so $C A/b$ leaves half the available length rate.
Thus (3) holds with the additional cover weight on the
enlargement, with constants depending on $A$ and the
base weights $e^{A n_b(X)}$ retained once. A change from
fine sites to their parent cells maps a connected cover
to a connected cover of radius $\lceil b/L\rceil$ with
at most the same number of balls. Enlarging this output
radius retains the estimate.

For a site-hit version suppose the input bound summed
over base supports hitting a fixed site is $R$, with
the costs just specified. A decorated support hitting $z$
has a base site $x$ at distance at most $D$ from $z$.
The remaining rate gives a factor $e^{-c_L d(x,z)}$.
Summing over $x$ costs at most $C_L$ uniformly on the
torus by a lift to shortest representatives. Output hits
cost another at most $L^4$. Derivative directions growing
as $(1+d(o,e))^2$ from an anchor $o$ of the component,
and any fixed slot distance moment, cost a fixed power
of $1+b$ times a polynomial in its cover number. This
follows from the diameter bound $(2b+1)n_b$ in maximum
distance. Distribute fixed derivative marks first and
use a spare unit of support exponent and a constant
per slot as above. A fixed power of the number of
vertices is paid by an arbitrarily small fixed exponential
per vertex. The derivative estimate may use a larger
constant at fixed $L,h$. It is not a claim that a
differentiated open end is $O(L^{-3/2})$ uniformly in $L$.

Finally let $R'$ be the resulting per-site sum of independent
decorated majorants with one spare cover unit on the lattice
of the intersections and $V_b=(2b+1)^4$. For unordered
collections with the exponential divisor, the sum over
connected collections hitting a fixed site and having
at least $m+1$ vertices is at most
$$
                  R'\frac{(4 V_b R')^m}{1-4 V_b R'},
                    \qquad 4V_b R'<1 .                              \tag{5}
$$
Mark a root hitting the site, take a spanning tree and
place a child at an intersection with its parent. There
are at most $V_b n$ sites for a parent of cover number
$n$. For $j$ children use $n^j e^{-n}\le j!$.
Ordering the children cancels that factorial in the
labeled tree sum with the exponential divisor, after the
root has been marked. There are at most $4^k$ plane
rooted trees on $k$ edges by the depth-first walk.
This proves (5), also for restricted collections by
discarding restrictions in the majorant. The independent
slot encoding is essential here: no extra factorial for
pair assignments is to be paid on top of this tree sum.

## 4. Exact scale requirement for the changes

With $y$ the incoming comparison coupling, use the November
bump $S_y=\exp((\log\log y)^2)$, $b\le C(1+\log y)^2$.
Suppose the gauge estimate on a specified component of
$s$ seeds supplies $e^{-c_L S_y^2 s}$ and the base and
selection halos have both total size and total connected
cover number at most $C_L(1+b)^k s$, with multiplicity,
for fixed $k$. For example, when successive seeds along
a spanning tree are at distances at most $C_L b$ and
their halos have radius $C_L b$, the tree paths and
halos cost at most $C'_L s$ balls and $C'_L(1+b)^4 s$
sites. Allow also $e^{C_L(1+\log b)s}$ placements
at fixed site as on pp. 967–968. Then (3)–(4), even with
a fixed power of $y$ per seed and any fixed support
exponent, give a total exponent bounded above by
$$
        -c_L S_y^2 s+C_{L,h,k,A}\big((1+b)^k+1+\log y\big)s
                      \le-\tfrac12 c_L S_y^2 s                       \tag{6}
$$
for sufficiently large $y$. Indeed with $t=\log\log y$
the positive terms are bounded by $C' e^{(2k+1)t}s$
and the negative magnitude is $c_L e^{2t^2}s$.
The sum for $s\ge1$ is bounded by $2e^{-c_L S_y^2/2}$.
This proves absorption of simultaneous changes whenever
the seed estimate holds jointly for the same fields.
It gives no seed estimate for the measured straight-link
kernel. In particular (5) needs a small elementary
activity **after** the gauge calculation. No volume
normalization has been divided out in deriving (1)–(6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
