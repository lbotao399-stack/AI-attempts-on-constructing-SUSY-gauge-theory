# One finite prescription for repeated overlap breaking contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E08 at E07, E15 and E16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the overlap law and inputs](overlap_repeated_target_dec23.md).

## 1. Before the gauge or fermion integral

Use every field and component of [local products §1](overlap_local_products_dec23.md)
and any fixed number $r$ of the original
[breakings](overlap_repeated_target_dec23.md). They have distinct
physical test arguments and are odd in the original field
order. The site weight of each of them is $a^{-1/2}/g$.
Write $k$ for the number of equations, $Q$ for the number of
ordinary gluinos plus all gluino slots of the singlet vertices
(including currents), and $d'$ for the number of arguments.
Use the full independent smooth joint test $\Phi$ in a fixed
physical support. Positions in masks and link coefficients
are always the original sites. All Taylor operations act on
the smooth test alone.

Use [the overlap terms (1)](overlap_edge_defect_dec23.md)
with the entire convolution force, central difference,
$2\gamma(F)\cdot(D_m\lambda)$ and marked cubic in the
given order. Mixed pairs use $-C^{-1}$ before the row
projections. For field pairs selected in the operation use
the skew polynomial of [current extension (1)](overlap_current_products_extension_dec23.md)
for the covariance $-D_m^{-1}C^{-1}$. Keep the same mass in
the original [equation correction](overlap_edge_target_dec23.md)
and in the vacuum.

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
as in [local products (2)](../november_majorana_transfer_20261201/wilson_local_products_dec23.md). For a breaking use
its anchor. In particular an ordinary pair has a constant
jet. The singlet count includes both kinds of decoration.
The coefficient for $H$ is
$$
 C_H=\sum_{\substack{F\subseteq H\\\mathrm{field\ edge\ subsets}}}
                   (-1)^{|H|-|F|}R_F .                            \tag{2}
$$
This agrees exactly with the extra Taylor order in
[the one-breaking construction §1](overlap_local_breaking_dec23.md)
for the field pairs on its domain. An internal breaking
pair can still occur upon integrating the remaining word.

## 3. Terms on equation pairs

For every subset $L'\subseteq A$ mark the following test
arguments, using only assignments in $L'$.

1. For each breaking with **exactly one** assigned equation
   mark that equation's argument, distinct from the anchor
   argument, with weight exponent one. Require its site to lie within
   $\lceil\beta^7\rceil$ steps in maximum distance of the
   breaking anchor.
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
$P=\lceil\beta^{14}\rceil$. Within an arbitrary connected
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

For each breaking used by at least one edge of $H$ or
$A$ in the summand, use the polarity polynomial through
$\lceil\beta^2\rceil$ terms in $D_m$ in **that vertex**,
and its marked derivative in the cubic, by
[segments §1](overlap_edge_segments_dec23.md). This localizes
new coefficients. The range from their anchor is $C\beta^2$
since one derivative bond touches the anchor in the cubic.
A field pair has range $C\beta^5$. Keep the exact breaking
at vertices not used by these edges. A mark of exponent one
in any jet of (4) necessarily uses a mixed edge of $A$.
A breaking used only in (1) necessarily uses a field edge.
Thus each newly touched vertex is localized, including in
terms where its last gluino has been removed. The force is
always the full force. In composing operations regard an
already substituted polynomial as unchanged upon a second
substitution. This is an operation on labelled vertex
expressions, so an unremoved slot remains associated to
its original coefficient. No truncation is made in the
defining action, equation or quadratic equation correction.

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
by [the estimate](overlap_repeated_bound_dec23.md) and the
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
whole pairs are even. For estimating the result only, use the same
polynomial in the remaining untouched breakings and the
same skew polynomial for the remaining Gaussian pairings,
after the exact equation contacts. The error is estimated
in the bound below.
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
