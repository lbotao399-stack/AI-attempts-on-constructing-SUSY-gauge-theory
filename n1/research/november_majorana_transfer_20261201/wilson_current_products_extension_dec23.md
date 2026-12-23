# Local products of Wilson currents in the physical source distributions

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E13 at
D03, E09 and E12. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Use the [target](wilson_current_products_target_dec23.md)
and [polynomial (1)](wilson_current_products_polynomial_dec23.md)
at **bc542ffd16f06934acc350d9dcde0fa0923d7fbc**.

## 1. A single prescription at all orders

Use [hierarchy (1)](wilson_joint_current_hierarchy_dec23.md)
with arbitrary fixed $k$ equations, $l$ ordinary gluinos, $c$
currents, $n$ explicit clovers and any fixed list of the even
unscaled patches there. Their respective site weights are
$$
          a^{3/2},\quad a^{5/2},\quad a^{1/2}/g,\quad a^2/g,
                        \quad a^4 .
$$
Keep arbitrary spin and color entries, the common $x,y,z$ then
time path and all observed grid edges of the target. Retain
the exact equation subtraction. One may either use the ordinary
clover–gluino Taylor pairs of hierarchy §2 throughout or omit
them throughout. No clover–clover pair is removed.

The calculation applies to any fixed spin coefficients on the
six plane rows. In the notation of [the pair bound §2](wilson_current_products_pole_dec23.md)
write the current row as $M(x)\lambda(x)$, with block on color
$i$ equal to
$$
        M(x)_i=\sum_{p\ {\rm positive\ planes}} A_p F^i_p(x).
$$
Each $A_p$ is a fixed spin matrix. For the original $S_\nu$,
$A_p=\gamma^{\rho\sigma}\gamma_\nu$ at $p=\rho\sigma$.
The result is multilinear in the individual choices. No current
is multiplied by a cutoff-dependent normalization.

For two current labels $i,j$ in their given order at fine sites
$x,y$, respectively, use the **field-order** contraction
$$
       \frac{a}{g^2} M_i(x)P_L(x,y)M_j(y)^T .                       \tag{1}
$$
Here the subscripts on $M$ label currents. The site coefficient
includes their two weights. Put $z=a(x+y)/2$ and $w=a(x-y)/2$
on the common lift. Holding every other argument independent,
let $T_{ij}$ act on the test by
$$
 T_{ij}\Phi=
 \sum_{\substack{0\le r\le3\\\text{Taylor orders}}}\frac1{r!}
 \left.\frac{d^r}{dt^r}\Phi(\ldots,z+tw,\ldots,z-tw,\ldots)
                                                 \right|_{t=0}.      \tag{2}
$$
Only $|x-y|_1\le 2L$ is used. This operation depends on the
normal jet along the pair diagonal. One can work on a fixed
larger support box at all sufficiently fine cutoffs. To avoid
any lift convention outside it, extend the original compact
test by zero and sum the local terms with midpoint in that box.
The original thermal signs remain on all fields.

Sum over **all partial matchings** of the current labels.
For each selected pair replace its two currents by minus (1),
use (2) on the test and remove the two odd slots with the sign
of moving them together and to the front in their original order.
Evaluate every remaining field in the actual integral. Include
the empty matching. At a zero Pfaffian this definition is still
polynomial since the only added inverse substitute is (1).
No observed matrix or gauge field is Taylor expanded. The support
of each added coefficient in the links has physical diameter at
most $a(6L+8)$.

In particular with two currents the added term depends on the
first four Taylor coefficients even when the other insertions
also collide. With four currents numbered in their original
order the double removals have signs $+,-,+$ for the partitions
$12|34,13|24,14|23$ before applying the spin coefficients.
Removing one pair cannot also remove a second pair that uses
one of the same odd slots.

## 2. Joint limit

Let $H_c$ be the resulting signed density, $H_\emptyset$
the vacuum density and $d$ the number of summed labels. Use
$M=8d+2$ for the total derivative order of the physical test
seminorm. Define $\mathcal J_c$ by the following explicit rule.

* Require $k=l+c$ and $n+c$ even, and use zero otherwise.
  Match equations to **all** ordinary and current slots as in
  [ordered tensors (3)](wilson_equation_current_tensor_dec23.md).
  Use the equation-first sign
  $(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$ for the partner
  permutation $\pi$. Each mixed contact uses $C^{-1}$ with
  equation index first. An ordinary partner contributes the
  inverse color metric. A current partner contributes one more
  clover in the color frame of the equation, with its matrix
  $A_p$ on the contracted spinor.
* Pair the $n+c$ clovers with the inverse color metric and
  [the six positive-plane entries $K_1$ of (1)](wilson_magnetic_cells_dec23.md).
  Include every plane sum from each current. Identify the test
  arguments at each successive contact. There is one physical
  Lebesgue four-volume per independent final position.
* Each independent patch contributes its integrated free Wilson
  Wick reading at the actual mass, as in
  [local words (2)](wilson_equation_current_words_dec23.md).
  The gauge observations have product probability Haar in this
  rule. The cube mass interval shrinks to zero. The patch factors
  may equivalently use the limiting mass zero.

For every fixed test support, orders, observation exponent $B_0$
and Fourier weight $s$,
$$
 \boxed{\displaystyle
 \mathcal A_s(H_c-\mathcal J_c)+
 \mathcal A_s(H_c/H_\emptyset-\mathcal J_c)
                         \le o(1)\|\Phi\|_{C^M}.}                  \tag{3}
$$
In particular, no extra projection onto an equation-saturated
subsector is made on the left. A term with a surviving
current–current contraction after subtraction gains at least
one power of $a$ up to logarithms. The [raw two-current lower
bound (5)](wilson_current_products_pole_dec23.md) at $m=0$
shows why the analogous statement for the unmodified product
would fail.

## 3. Proof with the unsaturated minors

First expand the equation minors exactly. If a matching in §1
was chosen, no removed slot can be an equation partner. The
permutation sign for a prescribed set of contacts is independent
of which pair is removed first, since exchanging two ordered
pairs is an even permutation. Apply (3) of the polynomial note
to every residual word and expand by complete pairings. This
costs less than every inverse power of $N$ after all sums.
There are boundedly many terms at fixed order. All tests used
so far are bounded by a constant times the stated seminorm.

In a fixed resulting matching, each current–current link could
have come from its inserted term or from the residual Pfaffian.
These choices have the same spin and gauge coefficients and
opposite signs. The joint test multiplier at $r$ such links is
therefore
$$
       \prod_{\{i,j\}\ {\rm matched\ currents}}(1-T_{ij}).
$$
The ordinary clover–gluino operations, if used, have disjoint
test variables from these operations. The integral fourth-order
Taylor remainder in each disjoint pair gives the bound
$$
     C(aL)^{4r}\|\Phi\|_{C^{4r+t}},
                                                                    \tag{4}
$$
where $t$ is at most the number of ordinary Taylor pairs.
Indeed apply the one-variable formula successively with
points $z\pm tw$ in each independent pair, using
$|w|_1\le aL$. This estimate does not use the distance between
different pairs.

Suppose $q$ equations meet currents and $h$ meet patch slots.
There are $k-q-h$ ordinary mixed contacts and
$p=l-k+q+h$ still free ordinary gluinos. Discard impossible
counts. Of the $c-q$ unassigned currents, $2r$ occur in
current pairs. Each of the other $u=c-q-2r$ must contract with
an ordinary gluino or patch slot. The weights and position counts
can be taken in the following order.

1. Ordinary mixed contacts and patch centers have weight $a^4$
   each. The $h$ patch hits carry fixed offsets and a further
   $a^{3h/2}$. Their paths are fixed once these centers are fixed.
2. A hit current has the equation site and weight $a^2/g$.
   Its clover now carries one adjoint path. Apply
   [the position count (4)](wilson_current_products_polynomial_dec23.md)
   to these $q$ sites, the $n$ clovers and the $p$ ordinary
   sites. The latter have another $a^{p/2}$ beyond their counted
   $a^2$ weights. All powers of $1/g$ cost powers of $\beta$.
3. Locate each of the $u$ currents within $2L$ of its partner.
   This costs only a power of $\beta$ and retains $a^{u/2}$.
   A current pair has one free site, one such offset and the
   test gain (4). Its net cost apart from logarithms is
   $a^{-4}a(aL)^4=aL^4$. None of these currents introduces
   a new path to a corner. The position count is uniform in
   the locations of the local polynomials. One can sum the
   free sites of pairs first and sum offsets relative to
   each partner, including at patch ties.

Thus the fixed matching is bounded in $\mathcal A_s$ by
$$
           C\beta^D a^{\,3h/2+p/2+u/2+r}\|\Phi\|_{C^M}              \tag{5}
$$
plus arbitrary-power errors. This argument keeps all gluinos
in a patch, including contractions between different patches,
and requires no convergence of a conditional inverse at a
specified gauge field. Since patches are even, $p+u-h$ is
even. A strictly positive exponent in (5) is at least one.

## 4. Leading terms and compatibility

Zero power requires $h=p=u=r=0$. Every equation partner is
then ordinary or a current and every such slot is used.
There are no selected current pairs. Return from (3) of
the polynomial note to the exact residual patch integral,
again with arbitrary-power accuracy. Each ordinary Taylor
term, when present, forces one ordinary mixed contact to
lie within $\lceil\beta^6\rceil$ of a specified clover.
This costs $O(a^4)$ up to logarithms from its free $a^4$
sum, by the same counting with this restriction. Both choices
of the ordinary prescription therefore agree in the limit.

For the remaining terms use the **no-front** theorem
[hierarchy (4)](wilson_joint_current_hierarchy_dec23.md)
at $k=l=0$ with $n+q$ clovers and all the original patches,
after separate quadrature of the ordinary mixed contacts.
There is one $a^4$ sum for each such contact. Quadrature errors
cost $C a$ times a first derivative and at most logarithms
by the polynomial estimate and (4) of that note. Identifying
two test variables uses the chain rule, with constants depending
only on order. This proves the first assertion of (3).
[Density §4](wilson_magnetic_density_dec23.md) gives
$\mathcal A_s(H_\emptyset-1)=o(1)$ and
$\mathcal A_s(1/H_\emptyset)\le2$. Its multiplication rule gives
the ratio assertion.

For a prescribed partition into groups one may first apply
the partial matching rule inside each group and then apply
the cross-group terms to the **remaining** slots. Every final
matching is obtained exactly once by restriction to the two
types of edges. This also holds after any further subdivision
of the edge list, by induction. The test operations commute
on disjoint slots, antisymmetry of (1) compensates reversal
inside a pair, and (2) is unchanged by simultaneous exchange
of its two arguments and sites. The equation contacts can be
interleaved by the same even-pair argument, always taking
test derivatives before evaluating contacts. These statements
hold before integration. If positions belonging to two groups
are separated on the support of the test, the cross Taylor
jets vanish eventually. This is compatibility of the chosen
extensions on nested and intersecting diagonals. It does not
assert that restricting a distribution anew to its singular
diagonal is defined.

The result gives no identification of the stress tensor,
surface terms or the current at the unknown interacting
critical mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
