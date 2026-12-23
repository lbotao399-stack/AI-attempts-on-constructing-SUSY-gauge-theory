# The one-front estimate with no curvature-pair subtraction

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
D02, E07 and E10 at D03–D04. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December UTC.
We prove [hierarchy (4)](wilson_joint_current_hierarchy_dec23.md)
on [the target sequence (1)](wilson_joint_current_target_dec23.md).

## 1. A uniform placement count

Let $q$ be the number of equation partners in the front and
$h$ the number in the patches. If no front is present put
$q=0$. Each of the $k-q-h$ ordinary partners cancels both
transports and gives a single $a^4$ site sum. There are
$p=l-k+q+h$ remaining ordinary gluinos. Keep nonnegative
counts only. The $h$ assigned sites are fixed up to patch
offsets once the patch sites are fixed. Likewise the $q$
sites are within one step of the front. When $q=1$ the
assigned site determines the front up to finitely many
choices. When $q\ge2$ take the front anchor first.

At all fixed positions apply [current limit §2](wilson_equation_current_limit_dec23.md),
blob **4adab53da42925ae99ab75b0c9407d87dec06c30**,
with the remaining gluino rows as in
[minor §§2–3](wilson_equation_current_minor_dec23.md),
blob **eb8f5f8146ef7320715a8a1f920e651f813d88da**.
In addition to $n$ explicit clovers and $p$ moving triplets,
each of the $q+h$ partners contributes one triplet transported
from its assigned site. Keep the local tensors covariant.
In a patch use the local gauge projection on the given
polynomial before replacing each assigned slot. Expanding
the local factors uses only boundedly many links and rows
at every fixed order. More explicitly distinguish the
following two counts.

* A carrier has a free adjoint index at the **large cell
  corner**. A patch with no assigned slots has no such
  index. With $h_i$ assigned slots its left derivatives
  have $h_i$ local color indices. The $h_i$ equation
  transports give precisely $h_i$ carriers, even when
  different slots of that patch are at the same site.
* Every unassigned gluino slot of the patch is still a
  site row inside the Berezin integral. For a monomial
  with $d_i$ such slots before assignment, $d_i-h_i$
  rows enter the row count of [strips (1)](wilson_cell_strips_dec22.md),
  blob **8b1b08810f3ba71ff450245649eeb9fdb91e2af6**.
  To use that estimate expand the local coefficient at
  fixed positions into its finitely many matrix entries
  and deterministic unit site rows. The cost of these
  rows is at most $C^{d_i-h_i}$, also at a tie. They
  impose no transport to the large cell corner. All
  their local link entries are other paths in that
  estimate. It only uses the periods and spin comparison
  here and does not use a physical spacing.

The presence of these factors removes at most boundedly
many bonds when selecting a long segment.
All terminal Fourier tails and all nontrivial arms longer
than $A=\lceil\beta^5\rceil$ are negligible after every
position sum by that proof. Polynomial weights from the
Taylor operations do not affect this statement. Retain
the short projected terms. As in [forest §4](wilson_spacetime_forest_dec22.md),
each component with occurrences has at least two, including
when a root is present, and has diameter at most $C_d A$
in the tree with terminal vertices identified. This is
less than $H_0/4$ eventually for the fixed cutoff rule
$H_0=\lceil\beta^6\rceil$ of hierarchy §2.

Let $u_0$ count components containing moving occurrences
and no fixed ones. Then
$$
  m_0=p+n+\mathbf1_{\{q=1\}},\quad e=m_0-2u_0\ge0,\qquad
  \#\text{placements}\le
               C\beta^D a^{-4u_0-4\mathbf1_{\{q\ge2\}}}.            \tag{1}
$$
Here the $h$ partner sites are fixed as are the $q$ sites
after choosing the anchor for $q\ge2$. Each component
without fixed data uses one site in the box and each other
choice is within $C_d A$ of a reference. The fixed patches
and ordinary contacts are separately summed with $a^4$
each. All estimates remaining below include the summation
of Fourier entries in the stated $\mathcal A_s$.

## 2. Summing an unhit front on this sequence

At $q=0$ the complete front can be kept intact in each
term. Moving its slots across the matched or unmatched
ordinary fields uses just the odd parity of the whole
front. The position and choice of every ordinary Taylor
pair are independent of the front site, and there is
no triple. The short projection is on the **whole arm**
and is independent of this site as well. For bounding
a discarded long term the particular free segment can
be chosen separately for each front site.

The current sum costs at most $C a^{-2}\beta^D$ including
its physical weight, by the occupied-slice argument of
minor §2. Specifically, with all other positions fixed,
there are boundedly many static slots and at most $C_d A$
spatial factors after projection. [Occupied (1)–(3)](wilson_spacetime_occupied_dec22.md)
uses the physical-time bound $Z_2/Z_1\le2$ on the
corresponding traces, original joint coherent compression
at ties and one derivative on any of those spatial factors.
For front profile $f$ its cost is bounded by
$$
 C a^{1/2}a^{-1}\left[
 \sqrt\beta\,\sup_t\|f(t,\cdot)\|_2
   +\beta^{-1/2}(1+C_d A)\|f\|_\infty\right]
 \le C a^{-2}\beta^D\|f\|_\infty .
$$
The counting two-norm on a slice uses at most $C a^{-3}$
sites. This uses only the stated count of factors, monotone
arms shorter than the time period, the mass cap, and the
two spin traces. No equality $N=36b^2$ is used here.

For $B$ move the free front first with its sign and use
[Ward (21)](../stage30_20261124/wilson/ward/current_and_ward.md)
on the remaining projected word. The current sum now
uses a central physical difference of the front test,
bounded by the first derivative. The other contribution
is the complete odd variation with factor $a^{-1/2}$.
Its cost is at most $C a^{-1/2}\beta^D$ before the other
position counts, since a link differentiation acts on
at most $C(1+A)$ active bonds with bounded representations,
and a gluino becomes a clover with its actual $1/g$.
Differentiate also the local tensors, the remaining
observed matrix entries and all original rows, as in
[free front (4)](wilson_spacetime_ward_dec22.md). Long
terms were bounded with the entire original $B$ at fixed
sites before this identity. These bounds use an arbitrary
smooth joint profile with the other positions fixed.
Any Taylor operations on those arguments commute with
the front difference. The sum of all required derivatives
is bounded by $C\|\Phi\|_{C^M}$ for $M=8d+2$.

## 3. Powers and the fraction of placements requiring a Taylor gain

With fixed powers of $\beta$ allowed, the remaining powers
of $a$ after (1) and §2 are
$$
\begin{array}{c|c}
 \text{insertion and hits}&\text{power}\\ \hline
 \text{absent}&p/2+3h/2+2e\\
 S_\nu\text{ or }B,\ q=0&-2+p/2+3h/2+2e\\
 S_\nu,\ q=1&p/2+3h/2+2e\\
 B,\ q=1&-1+p/2+3h/2+2e\\
 B,\ q=2&-3/2+p/2+3h/2+2e\\
 B,\ q=3&p/2+3h/2+2e .
\end{array}                                                         \tag{2}
$$
Indeed the site weights of the free rows, explicit clovers
and fixed assignments give $5p/2+2n+3(q+h)/2$. Add
$-1/2$ for a hit breaking or $1/2$ for a hit current,
or use §2 for a free front. Subtract the count in (1)
with $4u_0=2(m_0-e)$. The power for no front has
$p+h$ even. With a front $p+h+q$ is odd.

If $e\ge1$, the lowest resulting power for a free front
is $1/2$ since $p+h$ is odd. All other powers in (2)
are positive as well. At $e=0$ the moving occurrences
are all paired, in components separate from the fixed
ones. We check every marginal or negative case.

* For a free front and $h=1$, the lone fixed triplet
  must meet a moving triplet, contradicting $e=0$.
  For $h\ge2$ the power is already positive. With
  $h=0$ only $p=1,3$ require a gain. An odd number
  of moving ordinary gluinos forces a clover–ordinary
  pair.
* For $B$ with $q=1$ only $h=0$ and $p=0,2$ require
  a gain. The $p+1$ ordinary and assigned equation
  occurrences together are odd. A clover must meet one
  of these occurrences. If it meets the equation,
  precisely the triple of hierarchy §2 is available.
* For $B$ with $q=2$ and $h=0$ only $p=1,3$ require
  a gain. Again there is a clover–ordinary pair.
  For $h=1,p=0$ the fixed patch occurrence must
  meet a fixed front occurrence, so the front anchor
  has only $C\beta^D$ choices given the patch. This
  saves four powers. All other cases with $h>0$ have
  a positive power.
* The only other nonpositive entries are the zero
  powers at $p=h=e=0$ for no front, a hit current
  or a three-hit breaking. These are computed in §4.

In the cases needing a Taylor gain take one of the indicated
pairs. If a mobile component comes within $2H_0$ in fine
lattice distance of another such component, a removed
ordinary contact, a fixed anchor or any patch site, (1)
gains $a^4$ up to powers of $\beta$. Indeed one independent
choice is replaced by polynomially many choices in $H_0$.
The same gain holds near a root as only boundedly many
cells meet the support. Thus we can assume each mobile
pair lies in one cell, uses its short tree path and has
no other eligible partner. For $q=1$ its equation, if
present, is the only possible triple leg. For $q=2$
the forced legs are fixed and disjoint from the indicated
mobile pair. Consequently on these tuples the alternating
sum factors by $1-P_{uv}$ on the chosen pair. Taylor's
formula in the original clover argument improves the
bound by $C a^2 H_0^2$, including with the front derivative
of §2. The smallest exponent before the gain was $-3/2$.
Every term so treated is at most $C a^{1/2}\beta^D$
times the stated seminorm. In particular no estimate
for a clover–clover pair was replaced by zero.

### One surplus equation

For $k=l+1$ substitute $p=h+q-1$ into (2) for the breaking.
The four exponents in order $q=0,1,2,3$ are
$$
       2h-5/2+2e,\qquad 2h-1+2e,\qquad
       2h-1+2e,\qquad 2h+1+2e .
$$
The first requires $h\ge1$. At $h=1$ the lone patch
occurrence forces $e\ge1$ as above. Thus the first
power is at least $3/2$. In the middle two the only
power below one is $-1$ at $h=e=0$, where the just
proved mixed-pair or triple gain is two powers.
The fourth is already at least one. This proves
hierarchy (5), including all residual minors.
In particular at $n=0$ neither of the two exceptional
pairings is possible. With $q=1$ the assigned site
would be a singleton. With $q=2$ the one mobile
ordinary gluino would have to lie in a component
with a fixed occurrence, contrary to $e=0$.

## 4. The actual zero-power terms

We may return to the full sums at the three choices in
the last item above with $p=h=0$, since the discarded
$e>0$ contributions are controlled by (2). Every ordinary
gluino has been paired to its equation with identical
transports. If an ordinary Taylor pair is present,
the identified ordinary site must be within $H_0$ of a
specified explicit clover. One free $a^4$ sum then gains
$a^4$ up to powers of $\beta$. A triple at $q=3$ forces
an explicit clover near the breaking anchor, hence gives
$e>0$ before summing the anchor. Nonempty Taylor terms
therefore vanish at these three choices. This also proves
the claim about omitting all Taylor terms for no front:
the first line of (2) needed no Taylor gain at any order.

At $q=1$ for the current the actual contraction produces
one more transported clover with weight $a^2/g$ and spin
matrix of hierarchy §3. At $q=3$ for the breaking the
joint weight is $g a^4/4$ per anchor, with both oriented
neighbors and all three partner signs. Divide by $g$
in this case. Use [current limit §3](wilson_equation_current_limit_dec23.md).
The discarded face layer loses $a$ up to powers of
$\beta$ and moving the neighboring **test** to the anchor
costs $C a\beta^D$. The two spatially separated vertical
lines cannot have an isolated three-hit component. The
remaining axis is temporal, and the relative rotation of
the two neighbors is exactly trivial. In the notation of
[ordered tensors (5)–(6)](wilson_equation_current_tensor_dec23.md)
the two orientations on this axis give precisely (6)
with $\mu=0$. This calculation still holds with the
extra singlet patches. They introduce no triplet when
$h=0$ and at most a fixed number of excluded bonds for
the arm estimates. All the surviving elementary readings
now have just ordinary contacts, possible integrated
three-hit contacts, clovers and the patch factors.

Here are details for carrying the patches through the
remaining steps of [cells §§2–4](wilson_magnetic_cells_dec23.md).

1. First fix their sites. Use the previous long-arm and
   root estimates. A nonconstant observed label forces
   a root component with occurrences. It loses one free
   four-dimensional placement, up to powers of $\beta$.
   This remains true when a local polynomial touches a
   terminal link: only its boundedly many bonds are
   excluded from a chosen long segment. With no remaining
   occurrences a nonconstant terminal word has only the
   negligible long part. A short nonroot pair of clovers
   gives exactly the inverse metric times their relative
   dot divided by three. The independent rotation is a
   replacement in the insertion alone. Its segment avoids
   every link in the patches. In particular no factorization
   of the signed gauge measure has taken place.
2. Apart from errors tending to zero times the test
   bound, each pair is on its own vertical line in a
   common interval of length $3^{\lfloor\sqrt j\rfloor}$.
   Indeed the face and repeated-line counts in cells §3
   and boundary fraction there use the fixed-position
   estimate with the extra bounded word. For restoring the
   two full time sums in cells §4 a long relative product
   still has a free segment after excluding the bounded
   patches. Repeated lines cost $C b^{-3}$ times a fixed
   power of $\beta\,3^{\lfloor\sqrt j\rfloor}$, which tends
   to zero. The patch site costs are bounded by their
   $a^4$ sums throughout.
3. Fourier expand the zero extension of the joint test
   on a larger physical box with separate smooth cutoffs.
   Its product frequency bound uses $(1-\Delta)^4$ in
   each of the $d$ arguments, where $\Delta$ is the
   physical Laplacian in that position. The resulting
   product of eighth-order decays has uniformly summable
   tails in four dimensions per label. For an individual
   mode use [local words (1)–(2)](wilson_equation_current_words_dec23.md).
   Bound (1) with fixed patch sites controls the tail
   after both time sums in each pair and all spatial
   sums in its average. For each retained mode (2)
   evaluates all the pair and patch averages jointly.
   To see the exact word at this point, fix a determinant
   permutation and one Fourier mode. All remaining
   nonpatch gluino slots have been used. The integrated
   weight, apart from scalar signs, spin and color entries
   and the ordinary and triple quadratures, is
   $$
    (36^{-4})^{v+w}
       \left\langle
         \prod_{i=1}^{v} Q(\varphi_i;p_i,q_i)
         \prod_{j=1}^{w}Y_j
       \right\rangle .
   $$
   Here $v$ is the number of clover pairs after the
   possible current contraction and $w$ the number of
   patches. Use $Q$ of [spectators §1](wilson_magnetic_spectators_dec23.md)
   and $Y_j$ of local words §2 with the identified
   mode weights at physical arguments. No equation,
   cubic or Taylor factor is left inside these brackets.
   They contain **one** joint Berezin integral, with
   all unassigned patch rows including contractions
   between different patches. Local words (2) is the
   step that gives the product of scalar limits.
   Each patch contributes the free Wick scalar there
   with $a^4=36^{-4}b^{-4}$, and each clover pair gives
   its $K_1$ entry with a single four-volume. This is
   the same quadrature as cells §4. All equation pairs
   and triple anchors now use ordinary $a^4$ quadratures.

These steps yield the three tensors of hierarchy §3 including
the original signs in every placement. The positive-power
estimates survive division by $g$ since $1/g=\sqrt\beta/2$.
Finally $H_\emptyset-1$ is negligible in each $\mathcal A_s$
by [density §3](wilson_magnetic_density_dec23.md).
The inverse in that algebra gives the same limits for the
conditional ratios. This proves hierarchy (4).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
