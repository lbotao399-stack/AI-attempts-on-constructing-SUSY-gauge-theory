# Ordered Ward responses with overlap action contacts retained

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E08 at E07, E15 and E16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the targets and physical sequence](overlap_repeated_target_dec23.md).

## 1. All ordered action derivatives

Use [the higher blocks (1)–(3)](overlap_repeated_blocks_dec23.md)
with all its hypotheses. Let $O$ be the full spectator
polynomial, including the original quadratic correction,
field pairs and test jets before appending profiles.
It may contain arbitrary fixed numbers of the singlets,
currents, ordinary fields, equations and explicit
clovers of [local products](overlap_local_products_dec23.md).
Include the original terminal multiplier in $O$, initially
smooth. All derivatives below act on every surviving
field, on all coefficients and on this multiplier.
For [the full variation](ward20_current_and_defect.md) use the ordering
$q_1\cdots q_n O$, with $q_n$ acting on $O$ first.
The following recursion transfers these derivatives
through the **original** density. Begin with $W_0=1$,
where the subscript denotes the number of transferred
profiles, and use
$$
       W_{j+1}=(-1)^j\big(A_{(j+1)} W_j-q_{j+1}W_j\big).
                                                                    \tag{1}
$$
This $W_j$ is an insertion, distinct from any terminal
gauge edge. Thus
$$
\begin{aligned}
 W_1 &= A_{(1)},\\
 W_2 &= A_{(1)}A_{(2)}+A_{(1,2)},\\
 W_3 &= A_{(1)}A_{(2)}A_{(3)}
        +A_{(1,2)}A_{(3)}-A_{(1,3)}A_{(2)}
        +A_{(1)}A_{(2,3)}-A_{(1,2,3)} .
\end{aligned}                                                       \tag{2}
$$
In particular $A_{(1,2)}=q_2 q_1 S$, including the
derivative of the first transformation's coefficients.
For any remaining polynomial $V$, the Ward identity
applied to $W_j V$ reads
$$
   \langle W_j q_{j+1} V\rangle
      =(-1)^j\langle(A_{(j+1)}W_j-q_{j+1}W_j)V\rangle ,
$$
since $W_j$ has parity $j$. Here and below brackets
use the original thermal denominator. Therefore
$\langle q_1\cdots q_n O\rangle=\langle W_n O\rangle$
at every cutoff. This is valid on all gauge fields in
the integrated sense of the original Ward identity.
No inverse of a local vacuum weight enters the recursion.

The derivatives $q_i$ in (1) use the odd Leibniz rule.
For instance on a product of link matrices the tangent
is inserted at each successive occurrence. On its
inverse use $q_i U^{-1}=-U^{-1}(q_i U)U^{-1}$. On
subsequent variations differentiate both endpoint fields
and the incoming adjoint coefficient of each such
tangent. On an ordered product of gluinos a derivative
has sign $(-1)^l$ with $l$ preceding odd factors.
Derivatives of the equation correction act on its rows,
the full kernel and the terminal transports. Derivatives
of the spectator polynomial act on every ordered factor
of the local skew covariance as in
[the first Ward calculation](overlap_local_ward_dec23.md).
All site masks and Taylor operations refer to fixed
test arguments and carry no field derivative. In
particular neither a differentiated local covariance
nor a term in which the second derivative acts on the
first tangent has been set to zero. The order-three
identity in (2) displays the two distinct ways a field
dependent coefficient can enter a higher block.

## 2. The finite counterterms and limit

Expand $W_n$ by (1) into ordered products of the $A_I$.
For each monomial evaluate the following two expressions.

* First use that monomial times $O$ exactly, with only
  the spectator operations. This includes all of $S$ in
  the derivatives. A singleton uses the equality (1) of
  the block note, without new subtractions.
* Second, use the enlarged prescription of that note on
  the **whole original list** of that monomial together
  with the original spectator labels. Include each
  spectator operation only once. Use the same spinor
  profiles and the same physical factors.

Let $\Delta_n$ be the signed sum of the **first minus
second** readings, using the coefficients in (1).
Before integration this difference is the finite sum
of the extra field and mixed subset operations and the
relative Taylor terms of the block note with their signs.
In particular its construction uses no estimate of
$\langle q_1\cdots q_n O\rangle$.
For any fixed $n\ge1$ one obtains
$$
 \boxed{\begin{aligned}
 &\langle q_1\cdots q_n O\rangle-\Delta_n\\
 &\quad=(-1)^n\,\left(\int h\,dg\right)
       \mathcal J_{S_1\cdots S_n+{\rm loc}}
             [(\partial^{\mu_1}\xi_1)^T C,\ldots,
              (\partial^{\mu_n}\xi_n)^T C]+o(1).
 \end{aligned}}                                                     \tag{3}
$$
The $n$ current factors stand **first**, in the stated
order, with vector components contracted using the
Euclidean metric. The tensor on the right is the
[local product rule](overlap_local_products_dec23.md)
with those currents present. The equation-first entries are
$-C^{-1}$, and $dg$ is product probability Haar
on the observed edges.
It requires $k=Q+n$, where $Q$ counts the spectator
gluino slots other than equations before matching.
Each current has its own argument, differentiated
before contact restriction. The estimate holds on
joint test balls of order $64(d'+Q+n+1)+3n$ as
defined in the block note. The $o(1)$ is uniform
for the terminal multiplier $h$ with $\|h\|_\infty\le1$
and the specified masses. The derivatives on the left
first require smooth $h$. The expression after their
transfer is a finite measure on the terminal variables
with the stated bound, so the combined identity extends
by that representation to bounded measurable tests.
No bound on individual unsummed derivatives of such
a multiplier is asserted.

To prove (3), first use (1) with the exact density.
The highest product of singletons occurs once in the
order $1,\ldots,n$ with plus sign. Every other monomial
contains a block of length at least two. The second
reading of every such monomial costs $C a\beta^D$
by blocks (3). In expanding the singleton product by
blocks (1), every term with at least one full breaking
tends to zero by [the repeated estimate (1)](overlap_repeated_bound_dec23.md),
using the other current factors as singlet vertices.
The term consisting only of currents has sign $(-1)^n$.
Use the extra Taylor order in
[the one-breaking prescription §1](overlap_local_breaking_dec23.md),
also obtained from the present scheme with no breakings.
The current limit is unchanged there. The central
difference divided by $a$ on one smooth test component
costs its first derivative. Its difference from the
corresponding continuum derivative is bounded by $a^2/6$
times the third derivative. Apply this in each independent
argument before making any identifications on the test.
The stated seminorm pays these costs as well as the
orders for the other terms. The calculation can first
be made with products of tests and then with joint tests
by multilinearity at the finite sites, or by density of
finite tensor sums on a larger box. The bounds use
joint derivatives, so extension requires no uniform
product-rank assumption.

## 3. Consistency and a nonzero second-order reading

For the ordered pair $(1,2)$ the actual identity behind
(3) is
$$
    \langle q_1 q_2 O\rangle
      =\langle (q_1 S)(q_2 S)O\rangle+
                       \langle(q_2 q_1 S) O\rangle .                \tag{4}
$$
The two terms need separate expansions. The same tests
in [the Hessian measurement §§1,5](overlap_repeated_hessian_dec23.md)
give opposite real signs at inverse-square order on
the two original terms. This does not determine their
sum by positivity. In the **sum of the two orders**
of (4) the two singleton products cancel exactly, both
before and after the prescription. Indeed the exterior
sign changes and the field and mixed operations are
equivariant under exchanging the labels. What remains is
$$
 \begin{aligned}
 \langle \{q_1,q_2\}O\rangle
    &=\langle(\{q_1,q_2\}S)O\rangle,\\
 \langle \{q_1,q_2\}O\rangle-\Delta_{12}-\Delta_{21}
    &=O(a\beta^D).
 \end{aligned}                                                       \tag{5}
$$
Here $\Delta_{12},\Delta_{21}$ denote the two choices
of $\Delta_2$. On the second line just the prescribed
higher-block remainders remain. The constants multiply
the test norms above. On tests with disjoint profile
supports the action Hessian is negligible after all sums,
since its local polynomial part has range $C\beta^2$
in fine units and the kernel tail with marked derivatives
costs less than every inverse power of $N$ by blocks §1.
More generally the singleton terms in an adjacent
exchange of two orders cancel after using the same
field convention, leaving the same power estimate by
the other blocks. One must not impose commutativity
on the ordered transformations before this calculation.

A fixed lattice gauge transformation rotates a gluino and
curvature at their site, and a path at its two ends.
The left and right parts of the original link tangent
therefore transform covariantly and the shift transforms
at its own site. Thus the infinitesimal gauge change
with field-independent parameter commutes with each
$q_i$. The pair factors have the same end actions as
the slots they replace. Derivatives of the gauge-invariant
action are gauge invariant. The Taylor masks, including
ones on grids with different corners, act on tests alone,
leaving the gauge rotations at their **original** labels.
The gauge identities consequently hold for (1)–(5),
including the action on every free color and terminal
argument. The estimates require no gauge rotation of
a terminal test to a constant.

Here is an explicit nonzero case of (3). Take two
equations tested by $C_{\delta\alpha}$ and
$C_{\eta\alpha'}$ on their spin indices and two explicit
clovers in distinct colors $i,j$ and distinct positive
planes $p,q$. Use those same colors for the two equations,
respectively. Use terminal one, the first equation and
clover in a small box and the second pair in a disjoint
box. Take $\xi_1,\xi_2$ supported respectively in those
boxes, linear in one coordinate near the supports of
the corresponding spectator tests, with smooth cutoffs.
Write the two constant nonzero slopes as spinors
$u_1,u_2$ in directions $\mu,\nu$. Then (3), with a
spectator test $\Psi$ in the order equations then
clovers, gives
$$
 \begin{aligned}
 -K(p,p;0)K(q,q;0)
  \big[u_1^T C\gamma^p\gamma_\mu\big]_\delta
  \big[u_2^T C\gamma^q\gamma_\nu\big]_\eta
      \int\Psi(X,Y,X,Y)\,d^4X\,d^4Y .                              \tag{6}
 \end{aligned}
$$
The four-volume integrals are over the two physical
boxes. The currents can move past both equations with
plus sign. The first matching crosses once, the product
of the two mixed signs is positive, and the other
matching is excluded by support. The gamma products
and $C$ are invertible. With a positive integral and
suitable spin entries both factors are nonzero.
This is a pair of contacts at distinct spacetime
positions. It does not imply propagation between them.

Equations (3)–(5) bound the remainders while retaining
the actual local terms in $\Delta_n$. In particular the
small second line of (5) does not mean that the microscopic
bracket vanishes or equals the physical momentum generator.
A comparison of the retained terms with normalized stress
and improvement insertions, anomaly matching, and an
interacting critical source functional remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
