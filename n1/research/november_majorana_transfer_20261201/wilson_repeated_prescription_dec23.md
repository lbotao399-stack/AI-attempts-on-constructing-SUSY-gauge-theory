# One finite prescription for repeated Wilson breaking contacts

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E08
at E07, E15 and E16. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC.
Use [the Wilson law and inputs](wilson_repeated_target_dec23.md).

## 1. Before the gauge or fermion integral

Use every field and component of [local products §1](wilson_local_products_dec23.md)
and any fixed number $r$ of the original
[breakings](wilson_repeated_target_dec23.md). They have distinct
physical test arguments and are odd in the original field
order. The site weight of each of them is $a^{-1/2}/g$.
Write $k$ for the number of equations, $Q$ for the number of
ordinary gluinos plus all gluino slots of the singlet vertices
(including currents), and $d'$ for the number of arguments.
Use the full independent smooth joint test $\Phi$ in a fixed
physical support. Positions in masks and link coefficients
are always the original sites. All Taylor operations act on
the smooth test alone.

Use [the linear and cubic Wilson terms](wilson_joint_current_pole_dec23.md)
with both hops and [the full marked bilinear](wilson_equation_current_tensor_dec23.md).
Keep the gauge force of the Wilson action and the actual
central difference. Mixed pairs use $+C^{-1}$ before the
row projections. For field pairs selected in the operation
use $P_L$ from [polynomial (1)](wilson_current_products_polynomial_dec23.md)
with $L=\lceil\beta^{7/2}\rceil$. The original signed equation
minor [at (3)](wilson_critical_products_dec21.md) applies
through zeros of the configuration Pfaffian.

Expand each breaking in order, as a sum with one or three
gluino slots. The breaking vertex is the base point $x$
in its defining formula, even when the gluino it supplies is
at another site. The list to be contracted now includes the
equation rows, the ordinary gluinos, the slots of the original
singlets, and the breaking slots. The last three groups are
called field slots below. The two allowed kinds of pairs are

* $H$, a partial matching of field slots. Omit any pair
  internal to one breaking. Keep loops internal to a singlet
  in the list of allowed pairs.
* $A$, a partial matching from equation rows to **field**
  slots. Each edge uses the actual equation contact, including
  the spin and color slots, the delta at the field slot and
  its assigned transport.

Take all such $(H,A)$ disjoint on individual slots, including
the empty matchings. Different edges may use different slots
at one vertex. An $H$ pair inserts the local skew polynomial
in field order. Put each $A$ pair in equation-first order.
Use the parity of moving these ordered pairs out in front,
remove the paired slots and keep the ordered residual word.
Use the original quadratic equation correction on the
**remaining** equation rows. In particular $(\emptyset,\emptyset)$
retains the entire original expression. The pair factors
include the original site weights exactly once, whether or
not any slot remains at a site. Each summand is a genuine
polynomial in the remaining fermions.

## 2. Terms on field pairs

For an edge subset $F\subseteq H$ take the graph on the
original field vertices. A loop sets $R_F=0$. Otherwise
take identity on unused vertices and the product of the
following operators over nontrivial connected components.
In one component let $t$ be its number of vertices, $e$
its number of edges counted with multiplicity, $z$ its
number of singlets excluding breakings, and $h'$ its number
of breakings. Use
$$
 j=3e+2z+3h'-4(t-1),\qquad
 \begin{cases}
  1-T_{j+1},&j\ge-1,\\
  1,&j<-1.
 \end{cases}                                                       \tag{1}
$$
Here $T_j$ takes the total Taylor polynomial through degree
$j$ along the simultaneous affine motion of the component
positions from their arithmetic mean to their actual values,
as in [local products (2)](wilson_local_products_dec23.md). For a breaking use
its anchor. In particular an ordinary pair has a constant
jet. The singlet count includes both kinds of decoration.
The coefficient for $H$ is
$$
 C_H=\sum_{\substack{F\subseteq H\\\mathrm{field\ edge\ subsets}}}
                   (-1)^{|H|-|F|}R_F .                            \tag{2}
$$
This agrees exactly with the extra Taylor order in
[the one-breaking construction §1](wilson_local_breaking_dec23.md)
for the field pairs on its domain. An internal breaking
pair can still occur upon integrating the remaining word.

## 3. Terms on equation pairs

For every subset $L'\subseteq A$ mark the following test
arguments, using only assignments in $L'$.

1. For each breaking with **exactly one** assigned equation
   mark that equation's argument, distinct from the anchor
   argument, with weight exponent one. Its site is at most one
   step from the anchor.
2. Mark every explicit clover, with exponent two. Also mark
   the clover at a decorated singlet if **every original
   gluino slot there** has been assigned an equation. Its
   exponent is two. Its test argument moves together with
   all these equation arguments by the chain rule. Each
   of them is at this very site by the deltas. Such a
   clover counts as one mark.

The exponents refer only to the weights used in the position
count. No field is rescaled. Join marks at fine maximum
distance at most $100P$ in the common lift, with
$P=\lceil\beta^6\rceil$. Within an arbitrary connected
component let $s'$ be the number of marks of exponent one
and $n$ that of exponent two. Write $w=s'+2n$. Use identity
unless the component has at least two marks, contains a
breaking mark and $w\le4$. In that case use the operator
$$
                           1-T_{4-w} .                              \tag{3}
$$
Use the same centroid construction on the distinct **mark
labels**, allowing coincident positions. When a clover moves,
translate its copies by the same displacement. Thus a pair
of breaking hits has a second-degree jet, a breaking hit with
a clover has a first-degree jet, and a meeting of four hits
has a constant jet. Leave pure clover products alone.

Call the product over these components $M_{L'}$, with
$M_\emptyset=1$. The coefficient for $A$ is
$$
 D_A=\sum_{\substack{L'\subseteq A\\\mathrm{mixed\ edge\ subsets}}}
                      (-1)^{|A|-|L'|} M_{L'} .                     \tag{4}
$$
This $D_A$ acts on tests. It is distinct from a Dirac
matrix. Use $C_H D_A$ on the test of the summand in §1.
The operations have disjoint arguments. A fully assigned
decorated vertex has no slot in $H$, a marked equation is
never a field vertex, and an explicit clover has no gluinos.
All other equations, even ones at the same positions, retain
their independent arguments. Rules (2) and (4) require no
knowledge of which residual pairings will occur in the
physical integral.

All non-anchor gluino slots at a breaking are at a nearest
neighbor. Each additional field pair has range $2L$ and
uses links at distance at most $2L$ from its slot, in
either orientation. The polynomial of every original
breaking and its link dependence have fixed finite range.

## 4. Locality and order at overlapping collisions

A nonzero edge of $H$ joins slots at polynomial distance in
fine units. A mixed pair at a singlet is an exact local
delta. An edge at a breaking in a new correction uses the
range specified above. A group of marked points used by
(3) has diameter at most $100P$ times the number of links
of its spanning tree. The fixed physical support may thus
be enlarged by a fixed small distance at large cutoff.
Only the prescribed external transports can run farther in
the added coefficients. The remaining uncorrected factors
are kept with their original dependence.

For clarity, an unused edge in (4) cancels with its deletion
whenever it cannot affect any marked component on any
subset of the other chosen assignments. In particular an
assignment to an ordinary gluino contributes no new term
of (4). If $A$ is nonempty, its identity contributions
cancel, so every surviving term contains a restriction to
a collision of marks. Even an assignment **removing** a
mark when a second equation meets the same breaking must
be kept in (4). A rule applied just to one hit in isolation
would miss this term. For a group of terms with mutually
separated sets of field and equation labels, the choices
of edges and the operators $R_F,M_{L'}$ factor over the
groups. The two subset sums then factor exactly. No connected
correction uses arguments from two groups at positive
physical separation for sufficiently fine cutoff. The same
statement holds for tests supported away from a collision
since the jets use only the indicated short displacements.

For an explicit extension in stages keep ordered slots,
original vertex types and independent arguments as labels
until all operations are done. Regard the sum of §1 as a
linear operation before the final quadratic correction.
On a residual word use the same subset rules with removed
slots unavailable and the original slot labels retained.
One may allow any subset of the slot pairs and any subset
of the possible proximity edges in §3. For fixed choices
write $U$ for this operation. Its empty term is identity
and $U-1$ lowers the slot count by at least two. Accordingly
$$
             U^{-1}=\sum_{\substack{0\le j\le
               \lfloor(k+Q+3r)/2\rfloor\\\mathrm{finite\ series}}}
                               (1-U)^j .
$$
At each step use the original fine labels in every mask,
and differentiate only the displayed smooth test. For a
larger choice $U'$ use $U'U^{-1}$ to extend the already
treated word. Its difference from identity is
$(U'-U)U^{-1}$. A term of the difference either uses a
new slot pair or a change of marked component through a
new proximity edge. In the latter case the difference of
the two component rules is evaluated directly, with every
connected affected mark still at the stated distance.
Unchanged separated factors cancel by factorization. The
same proof applies to adjoining further labels, acting
initially by identity on them. Intermediate inverses cancel
exactly in any nested sequence. This proves order consistency
without moving two jets past one another on a shared
variable. The signed pair removal also commutes with a
relabelling using the exterior permutation sign, since the
field covariance is skew and the orientation of a mixed
pair is fixed. All positional masks and test operations
are real.

The proximity rule is a common choice on the enlarged
domain. On a single breaking its finite jets need not equal
the earlier path-based triple terms. The two limits agree
by [the estimate](wilson_repeated_bound_dec23.md) and the
earlier one-breaking theorem. With no breaking, (4)
reduces to the empty operation and the entire prescription
on the spectators is unchanged.

## 5. The two finite cancellations

Fix a full mixed assignment $\Pi$ of all equations, then
a final pairing of all other slots. Write $G$ for the
edges of the latter pairing **excluding** internal breaking
pairs. Odd residual words integrate to zero. For each
$A\subseteq\Pi$ and $H\subseteq G$ the missing equation
pairs arise by the exact equation identity on the corrected
residual list. Their signs agree since permutations of
whole pairs are even. Replace only the remaining undivided coefficient
after these exact contacts by [polynomial (3)](wilson_current_products_polynomial_dec23.md).
The error for this step is estimated in the bound below.
At this point every summand has the same matrix entries
and total sign at the fixed assignment and pairing. Its
combined operator on the test is
$$
 \boxed{\displaystyle
 \sum_{\substack{H\subseteq G,\ A\subseteq\Pi\\
                       \mathrm{partial\ pairings}}}
                  C_H D_A=R_G M_\Pi .}                             \tag{5}
$$
Indeed a fixed $R_F M_{L'}$ has coefficient
$(1-1)^{|G|-|F|}(1-1)^{|\Pi|-|L'|}$, interpreting the
zeroth power as one. This proves (5) for arbitrarily many
overlapping assignments and retains every internal breaking
pair with its original field sign. It also shows why testing
for a fully hit decorated vertex after **deleting** some of
its slots would give a wrong operator.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
