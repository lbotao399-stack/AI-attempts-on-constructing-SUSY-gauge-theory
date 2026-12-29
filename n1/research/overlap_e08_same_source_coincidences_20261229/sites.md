# Releasing one equivariant site at a time

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. Fixed-site statement

In addition to the data of
[Common §1](common.md) prescribe any fixed
number of the following **single-site**
observations at $v_i$. Use unit weights
for now. Every site and stencil has the
physical gap from $L$. No other margin is
required.

| Type | Fine observation |
|---|---|
| $O$ | One centered ordinary coordinate contracted with its local equivariant color column |
| $E$ | One adjoint on the far left of the fine centered word, implementing an output multiplication with its local equivariant color column |
| $C$ | One invariant bounded Borel function of a fixed microscopic stencil minus its true unmarked vacuum mean |

Use the columns of
[Local §1](../overlap_adjoint_20261205/overlap_joint_schedule_local_dec26.md)
including polar columns, clovers, the rank
conventions and polynomial envelopes in $y$.
They use a fixed number of microscopic
links. The $C$ case includes the contracted
coefficient of two such columns at a single
matching site. The spin and charge matrices
can be included by linearity at fixed cost.
A centered coordinate refers to the ordered
ket letters, without additional fine pair
terms. Those terms belong to the scalar
part of the elementary expansion.

Take as fixed centers every site of the
other polynomially many small windows
and the prescribed fine coordinates and
adjoints of Common. It suffices to use
their centers enlarged by the window radius
in the separation test below. This list is
fixed **before** the local sites are chosen.
The windows considered here are those left
*after* long path removal. See
[Measurements](measurements.md) for the
order. One may add a deterministic site to
the fixed list. Define in fine site units
$$
 d_i=\max(1,\min\{\operatorname{dist}(v_i,z):
     z\text{ a fixed center or }z=v_j,\ j\ne i\}).                 \tag{1}
$$
Use periodic distance. There is a fixed
center, so $1\le d_i\le C_d M$. Ties and
coincident sites are allowed. A site added
just to ensure a nonempty set can only
weaken the estimate.

**Proposition.** With the true numerical
assignment fixed, in the variation norm
of Common, for any $\varepsilon>0$ the
coefficient with these additional
observations satisfies
$$
 C_\varepsilon M^{\varepsilon-5j/2}
 \prod_{i\in O} d_i^{-17/5}
 \prod_{i\in E}\min(M^{-5/2},d_i^{-17/5})
 \prod_{i\in C}d_i^{-14/5}                                         \tag{2}
$$
as an upper bound. Here $j$ counts only
the original prescribed fine output
multiplications of Common. We keep the
signed gauge and fermion integration for
each fixed assignment. In particular we
do **not** take the modulus inside the
integral at the start. The bound permits
arbitrary deterministic dependence of a
bounded exterior or output test on the
assignment.

## 2. A one-site pure increment

First suppress all other marks and
inspect nothing. The pure increments
$G_l(v_i)$ of a single site, summed in
norm over **all** anchors at $l<N$,
with the last-step cover reserve, cost
at most
$$
                         Q_N H_l^{-\sigma_i},\qquad
 \sigma_O=\sigma_E=17/5,\quad\sigma_C=14/5,\quad
                       \log Q_N=o(\log M).                         \tag{3}
$$
This total-root estimate has no counting
factor $L^4$ at a step. Indeed take
the raw held-stencil estimate of Local
§2 with no site weight. A single
site uses the same bound on the costs
anchored at its first parent, with the
sum over paths paid by its spare cover,
as in the total-input estimate there.
For adjoints use
[Adjoint §§1–2](../overlap_adjoint_20261205/overlap_mixed_local_dec25.md)
on the ordered raw letters. In more detail,
right exterior multiplication of the
fine characteristic polynomial by the
assigned linear form is evaluation on
one $X^\dagger$ on the left of its ket,
with the sign from the position. Repeated
right multiplications reverse this word.
The substitution takes that linear form
to the actual output column. This is
[Chain (2)](../overlap_adjoint_20261205/overlap_occupied_chain_dec24.md)
and the ordered right multiplications
in Adjoint (1), also on a coefficient
with other insertions. There is no need
to commute that adjoint through a
centered letter. Suppressing the other
labels leaves one odd raw singlet either
way. Retain its gauge dependence in
the first push. Equivariance includes
the slot and gives the singlet even
at an embedded site. Neither a Borel
frame function nor a separate color
entry is assigned a smooth jet.

After that first push the linear
multiplier in the total-root norm at
a step of ratio $L$ is at most
$C_j L^{-7/2}$ for one odd occurrence
and $C_j L^{-3}$ for an even one by
Local §2. The one open adjoint must
pay for a curvature in the former
estimate. Use Local (4) without the
child count to get $L^{-17/5}/2$ and
$L^{-14/5}/2$, respectively. Include
the lost first ratio and all first
push factors and end constants in $Q_N$
as in Local (5). Use the fixed extra
cover on output of the last step only.
This proves (3) at every allowed
intermediate cut.

The single odd label has no scalar.
For $C$ write $m$ for the true
unmarked expectation of its stencil.
Let $e_{>l}$ be the deterministic
scalar of this stencil already extracted
on integrating down to $l$. The scalar
of the centered site there is
$$
                e_{>l}-m=-\mathcal V_l(G_l(v_i)),                  \tag{4}
$$
where $\mathcal V_l$ is the remaining
one-input scalar evaluation in the
vacuum units, including the final
unmarked evaluation. This equality
uses linearity and the normalization
of the empty word. The norm of
$\mathcal V_l$ on the total-root input
is bounded independently of $l$. Use
the same even estimate including each
extracted scalar on steps to a fixed
late level, sum the geometric series,
then the finite lower-level and
vacuum bounds of
[Limits §2](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md).
This argument allows the entire fixed
period in the constant. Thus (3)
pays for (4) too. Subtracting only
the value on the identity connection
would not give (4).

## 3. Inspection levels on a common history

Use [Actions](actions.md) and its powers
$R,D$, enlarged in the same order if
needed. Use the common $r$ of Common
with $0<\tau<1$. For $E$ use the
following deterministic choice.

* When $M^{-5/2}\le d_i^{-17/5}$ leave
  this adjoint assigned on the far left
  all the way to the output. Count it
  with $j$ in Actions (1), with its
  bounded site coefficient.
* Otherwise treat it as a raw adjoint
  for a one-site release.

This choice does not change the coefficient.
At a fixed history it is the identity
of ordered substitutions in §2. In
implementing the first case move its
letter only past other **assigned
adjoints** to put it on the far left.
That costs just the permutation sign.
Its held gauge coefficient is still a
window in all comparisons.

For each site to be released take the
first $r_i\ge r$ at which the distance
from the other local sites and all the
fixed centers exceeds $C D$ in that
level's units after taking parents.
Include every site of the other windows
if using a center without enlargement.
Use the centers as in (1) with $D$
larger than their radii. Centered
rounding then changes the distances
by at most a fixed constant in the
level units. One can equivalently
use the first level with
$d_i/H_{r_i}>C' D$ for a large $C'$,
using $r_i=N$ when there is no such
intermediate level. Eligibility persists
on the finer levels. We have
$$
       H_{r_i}^{-\sigma_i}
             \le C(y^B m_r)^{\sigma_i}\,d_i^{-\sigma_i} .          \tag{5}
$$
For $r_i=r$ use $d_i\le C_d M$.
Otherwise bound $d_i$ using the preceding
ineligible ratio and Step (3) in Actions.
The same argument covers never eligible
sites at $N$, for which $d_i$ itself
is at most polynomial in $y$. The
extra fixed center need not itself
carry a window. The physical positions
of $L$ are already at the required
gap on all these levels.

Take the first clean expansion on each
eligible site as in
[Integration (3)](../overlap_adjoint_20261205/overlap_breaking_multiple_release_dec28.md),
using the ball about its actual ancestor.
For $L$ take the *single* simultaneous
expansion of Common. A fixed term has
the refined profiles, one stopping level
$s$ for $L$ when nonempty and levels
$s_i\ge r_i$ for the released sites,
including $N$ for last leaves. A site
not released remains a window or fine
letter. No absolute value has yet been
taken.

Use the comparison of Common §4 from
fine to coarse on the resulting groups.
One group is the full physical list on
its current tuple, and every local group
is a single site. The following checks
justify combining the comparisons.

1. At any successful cut $s'$ the
   success group has distance at least
   $cD$ from every other active group,
   previous action and other inspection
   already met. For two local sites use
   eligibility of **this** group at
   $s'$, which compares with every
   site, including another that never
   releases. For an earlier action
   from a finer level its support
   projects to within $C(1+R b_N)$
   level units of its original site
   before the polynomial displacement
   enlargement. The same holds for the
   projected inspections. For the physical
   tuple the fixed margin applies at
   every one of the relevant levels.
   Its refined boxes need not miss one
   another. All earlier inspections of
   the *same* group are strictly coarser
   than its successful cut and are
   therefore still external there.
2. Use the separate inspection variables
   or the inclusion and exclusion of
   Integration §3 for the fixed number
   of groups per level. At radius one
   every packing entry with assigned
   flags acquires at most a fixed
   factor per step, allowed by the
   ratio and delay choice there. The
   number of expanded histories is
   at most $2^{C N}$, a fixed power of
   $M$. The small-radius comparisons
   beat this cost. Mixed terms with
   a group being cut have spare cover
   by the distances just checked,
   retaining the actual anchor at the
   extraction of a number. A pure
   release has its own whole exponent
   as in Common (2)–(3) or its one-site
   value (3)–(4) here. An already
   released action, including a number,
   fits the small-radius comparison for
   the next group. Compare **exact**
   histories with just the previous
   replacements made.
3. The held unions use the ordered list
   of original letters, also at a
   coincident site, and the frame rule
   of Common. Full color contraction
   is essential only in inferring (3)
   for the isolated pure site. Other
   difficult terms, including those
   with an open color at a fixed frame,
   are subject to the small-radius
   comparison before using (3).
   A merged vertex in the first push
   remembers all its labels, including
   a visit to a marked face. There
   is no assumption of independence
   between two stencils near one another.
4. At the absolute stage the intermediate
   actions satisfy the distance
   requirements of Actions §1. For
   distinct levels use eligibility of
   the coarser successful site against
   the finer site's original position,
   or the fixed margin from $L$.
   Remaining fine adjoints include
   last leaves of type $E$. Any such
   leaf is still to the left of the
   microscopic centered word. The
   short reordering through a released
   block has no contraction by these
   same distances. One may discard its
   output gain in bounding a last leaf.
   For a leaf of type $C$ bound its
   centered value directly.

Thus for each tuple use Actions (1) with
the unselected bound, the price of
Common (3), and for each successful
site the factor in (3) here. That
factor is also valid for $s_i=N$
since $H_N=1$. For a site use
$$
      H_{s_i}^{-\sigma_i}
        = H_{r_i}^{-\sigma_i}\!
             \prod_{r_i\le l<s_i} L_{l+1}^{\sigma_i}.              \tag{6}
$$
At each level of any growth in (6) or
of a physical refinement there is a
required failure. In Actions (3) allow
one additional fixed power of the ratio
for each local site. Keep just one
failure on a level, omitting levels
of inserted blocks. The number omitted
is bounded by the number of groups.
This pays all the products in (6)
together with the physical counts and
test losses. Choices of levels cost
only a polynomial in $y$. Finally
use (5), $m_r\le e^{y^\tau}L_r$ and
$\log Q_N=o(\log M)$ in (3), allocating
arbitrarily small power losses at the
outset. The signed errors remain
negligible even after any of the
following position sums. This proves
(2).

The use of varying $r_i$ here does not
assume control of a large positive
power of $m_{r_i}$ for a physical
insertion. The initial price in (5)
is an **inverse** power of the available
distance. All high-weight physical
positions still use the common $r$.
