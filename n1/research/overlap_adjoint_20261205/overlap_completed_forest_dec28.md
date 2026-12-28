# One ordinary path on the physical graph at all square-summable widths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E07.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **03dc20255910a1c78fa128c71eb5be8e3b9f642d**.

Use the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturation strata and one original signed vacuum division. Keep
the increasing schedule, almost-every-coupling and zero-energy
selections and the cutoff limit at fixed selected period before the
period limit. Assume the cited adjoint estimates with their hypotheses,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Schedule §§1,5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Near (1)–(3)](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Raw §§1–3](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Rays §§2–3](overlap_breaking_rays_contacts_dec28.md)
  **f49dbe7b9e69e638c3c9f44890d7ba02c853df76**.
* [Count §§1–4](overlap_local_ward_count_dec28.md)
  **6fe99629fe49e47eff333bb7e856a4a6966047c8**.
* [Endpoint §§1–3](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Nested §§4–5](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [Transport (1)](overlap_breaking_rays_graph_dec28.md)
  **ff60536f019acea0e09020f47f0f534009ff0869**.
* [Paths §2](overlap_unmasked_paths_dec28.md)
  **98f06b5d4b49ec73924d374882fc102e2e5a05f1**.
* [Networks §§1,4](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Averages §§1,3–4](overlap_reconstruction_averages_dec27.md)
  **1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
* [Widths (1)](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
* [Source §2](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Graph §§2–3](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Angles §2](overlap_spectrum_angles_dec25.md)
  **adbbd09d7f19999bfd1356b3c84a31726c380523**.
* [Forest (1)–(3)](overlap_division_forest_dec25.md)
  **9417225582a158e7f1eb2ebd5f8e1df18fb2499b**.
* [Table §§1–2](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Family §§1,3](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Centered (1)–(5)](overlap_completed_centered_dec28.md)
  **fd7c8717c107e304efd44ab1954b0f9909ca03cc**.

## 1. The coefficient and the retained projection

Fix the sufficiently large output level $t$, selected period $d$,
fine spacing $a=a_N$, $M=a_0/a$, and $y=x_N$. Keep one continuing
microscopic $U$ of Raw §1, with its charges and allowed masks,
on the original smooth test ball. Take the derivative of a current
on the complete test as in Near (8). Take a bounded list of
scalar entries of Near (1), each containing at least one path,
with the original spins, shared births, noiseless choices,
four- and six-run rows, nested trees, rays and local partners.
Allow arbitrary bounded deterministic factors on the actual fine
sites in the units of Count (1). Use the **two square budgets**
of Schedule §5, including the counting budget on the root
weights times within-cell suprema for noiseless data. Normalize
the individual test bounds to one. Include the gauge averages
of Widths (1) and arbitrary joint Borel reads of the actual
fixed graph $W_0$ of Schedule §1.

Leave just **one** additional path. It is ordinary. Consider
the following two terms of Near (2) separately.

* Keep its centered letter at its actual terminal site $v$.
* Use its actual direct shift of one physical slot, with all
  remaining slots centered. Keep the designated slot and its sign.

There are no other unpaired elementary labels. Use $\nu$ for
either coefficient, including the ordinary $\sqrt a$, in its
original order. Use the invariant output variation of Networks
§1, with the $W_0$ argument held fixed. Thus the full exterior
output and history $A$ at $t$ can be tested jointly by any
norm-one function invariant under the induced rotations of
these output arguments. This is the projection appropriate to
the retained singlet insertions of Schedule. Then for a
$c>0$ depending only on the fixed list size,

$$
                  \boxed{\|\nu\|_{\rm inv}\le C_{t,d}M^{-c}.}       \tag{1}
$$

This includes the **value** of the centered term on the diagonal.
Centered (1) controls the difference from that diagonal even for
a fixed output frame. Here the removal of the value uses the
stated projection. The measured graph is never gauge averaged
as a test.

## 2. Reducing all scalar paths to the forest and the fixed grids

Throughout take $C_\epsilon M^\epsilon$ for an arbitrarily
small total loss, fixing it after the powers below. At the
specified site of the extra path the cost of the physical
insertion and the remaining letters is at most
$C_\epsilon M^{1/2+\epsilon}$ after integration. This uses
Transport (1) with at most one nearby support for the centered
letter. On a direct hit use Paths §2 with this terminal fixed,
the absolute sum over the physical root and offsets, and
Transport (1) with the residual coordinates but no remaining
physical sum. Both estimates retain each path at its actual
position. The factor $\sqrt a$ pays the half power in either case.

We use the two signed tests of Count §1 and Rays §2 **before**
these bounds. Include all true paths in the scalar multipliers
and all gauge positions. Keep the polarizations and source
permutations. Each actual terminal needs a witness as there,
apart from errors below every power. Its own physical slot
and the other slots of the physical stencil give none by Paths
§2. A path of length zero still has an exposed root. For an
error expand the whole coefficient at fixed sites, using the
chain and face truncations through $\lceil y^2\rceil$ blocks
and face logarithm $-y^2$ of Paths. The original first windows
and finitely many additional slot and chain windows can be
avoided in the proof of Endpoint §2. There are polynomially
many choices in $M$ and their absolute costs are polynomial
there too. Restore the full contracted marginal on every
surviving set. All restrictions depend only on the measured
positions. Count (1) pays all scalar site weights up to a
polynomial in $1+y$. Recall that $|w_{h,X}|h^{-2}$ is the
ordinary site envelope before $\sqrt a$ at a tree root $X$
of side $h$ in bonds, with counting square sum of the $w_{h,X}$
at most one over widths and roots. The fixed extra paths
and rays cost $C a^2$ at a site.

1. An ordinary fine half form contributes an extra $a$.
   Count §2 for one unpaired path costs at most $M^{1/8}$
   apart from the above losses and after removal of its
   $\sqrt a$. If this path is a ray the bound instead gives
   $a^{9/4-1/2}=a^{7/4}$ including the physical price.
   Both cases suffice.
2. A scalar pair of a path with a local column can be treated
   as one further path in the two signed tests. Its terminal
   is contracted with the actual local covariant column.
   This supplies no witness for that same path. Its root
   rotations are exactly those of a path in Count §1.
   Its scalar site carries the additional
   $C(1+y)^C a^2$ from the local column after the opposite
   half powers have canceled. Include its finite stencil in
   the excluded windows in the error only. The remaining
   scalar positions are fixed. For the two paths the cost
   without ordinary half powers is at most $M^{1-3/4}$
   by Count (2), also if both roots agree. The extra $a^2$
   suffices. This covers any term containing such a pair.
3. With an unpaired grid path, remove a noncancelling scalar
   ray by Count (3)–(4). The exception there is independent
   of the grid positions. At fixed scalar sites the one
   unpaired grid costs at most $M^{1/8}$ by the first test,
   so the bound is $C_\epsilon M^{-9/8+1/8+\epsilon}$.
   Equal-anchor pairs cancel in the color metric with the
   original spin signs.
4. Now remove the nonaxial representatives of $W_0$ by the
   distinct middle runs of Graph §3 as in Raw §2. All other
   reads have polynomially many straight runs in $y$.
   Apply the two tests again on the remaining marginal.
   There are polynomially many possible singleton roots and,
   for each, polynomially many possible sites of the unpaired
   path. Thus its cost without the half power is at most
   $C(1+y)^C h^{-2}$ at a given width, including the absolute
   sum over its sites and roots. In particular all fixed
   extra prescriptions and all tree sides $h\ge M^{1/100}$
   give at least the power $M^{-1/50}$.

It remains to take a single ordinary tree of side
$h<M^{1/100}$. For mixed scalar entries involving a four-
or six-run path, use Nested §4 and Table. Here are the
dependence checks for those replacements. For two extra
paths the two roots are fixed independently of the paired
site. A possible root of the ordinary tree is among the
fixed exposed ends and the other scalar roots, never a
mere turn or a contracted terminal. This list therefore
does not depend on the two-extra site. One can even sum
all $h^4$ ordinary sites for each such root, at cost
$h^2\le M^{1/50}$, holding those positions fixed in Nested.
The paired exceptional volume $C a(1+y)^C$ suffices.

For an extra against a tree the exposed small root can
depend on the moving site. The selected time interval in
Nested has length $3^{\lfloor\log_3(M)/4\rfloor}$, hence at
least $M^{1/4}/3$. The ordinary path has length at most
$4M^{1/100}$ and $C(1+y)$ runs. Even placed after that
site it cannot exhaust the interval, or remove all stretches
of $\lceil y^6\rceil$ there. Therefore use the exception
of Nested for the other fixed runs and the two paired
paths alone. Its volume is at most $C(1+y)^C M^{-1/4}$
with volume $a^4$ per site. The paired tree square bound
and the extra $C a^2$ give $C(1+y)^C M^{-1/8}$ by counting
Cauchy–Schwarz. Even the above $M^{1/50}$ cost for all
ordinary sites at the polynomially many possible roots
suffices. The argument is per scalar pair with all other
positions fixed. The surviving extra pairs have exactly
the straight connectors of Table on fixed positive grids.
A nested scalar or birth uses the genuine nested connector
after cancellation of the common descent.

## 3. Separating the widths in a fixed placement

Fix the widths of every nested label and gauge average for
this summand. Let $b$ be the number of these widths, counting
repetitions. In the interval $[1/10,1/5]$ take $b+1$ consecutive
open intervals of length $\gamma=1/(10(b+1))$, omitting the
division points. Some interval $(\alpha,\alpha+\gamma)$
has no width with $\log h_i/\log M$ inside. Use the first
one. Thus every such width $h_i$ satisfies

$$
             h_i\le M^\alpha
                   \quad\hbox{or}\quad h_i\ge M^{\alpha+\gamma}.  \tag{2}
$$

Call these lower and upper widths in this proof. In particular
the unpaired tree is lower. The choice uses no site or link data.

A nested scalar connector across the two ranges is small
**on the original coefficient**. Write $u$ for its smaller
and $w$ for its larger side in bonds, and $Y$ for its smaller
corner. Fix the other scalar positions. Each $Y$ has one
possible larger corner. If the two corners agree, sum the
weights over these common corners by Cauchy–Schwarz. If
they differ, the rotation at $Y$ requires $Y$ to occur on
the fixed exposed list or as the unpaired root. In the
latter case sum the two root weights there by
Cauchy–Schwarz and use the supremum on the larger weight.
In the fixed-list case there are polynomially many choices
and the extra root still obeys the first test. These
rotations use the complete connectors, even when the
unpaired terminal is on them. For each placement use the
polynomial site count for the unpaired path in §2, which
is uniform in all the scalar positions. The connector site
has at most $u^4$ choices, so the cost apart from losses is

$$
                   u^4 u^{-2}w^{-2}=(u/w)^2\le M^{-2\gamma}.       \tag{3}
$$

The birth multiplier is bounded at fixed $d$. Other scalar
weights still have their polynomial absolute sums. This
argument also allows the actual bounded deterministic site
profiles at both ends of the scalar contraction.

## 4. The remaining upper products

Take $h'$ the least ternary side at least $M^{\alpha+\gamma}$.
It divides every upper width and the fixed grids eventually.
Use all fixed axial representatives, fixed straight connectors,
upper gauge stencils and upper tree connectors on their actual
lines. The latter are products of $C(1+y)$ straight runs per
connector with endpoints on the $h'$ grid. Here one has
already canceled the common descent in each upper scalar.
The original lower gauge stencils, taken at fixed placements,
are gauge **singlets** on the fine links. Together with the
lower paths they occupy at most $C(1+y)^C M^\alpha$ fine bonds
in all. They are kept whole, with no smoothness requirement
beyond the original one.

On a line off the $h'$ grid the fixed axial representatives
have private interiors after the original common subdivision.
Replace their products by independent probability Haar as in
Averages §3. On the grid lines split the other upper products
at every intervening $h'$ vertex and every fixed polygon
vertex on the line. Keep a single variable for every common
interval, oriented as required. There are at most polynomially
many intervals in $M$. Replace every interval of length at least
$M^{\alpha+\gamma/2}$ by its probability Haar variable. For
this use of Source §2 omit the actual bonds of all lower
paths and gauge stencils, even when shared. Their number
and the number of cuts into the interval are at most
$C(1+y)^C M^\alpha$. For the error only, omit the physical
and first-read windows as in §2. Thus some remaining piece
has length at least $c M^{\gamma/2}/(1+y)^C$, eventually
above $\lceil y^6\rceil$ even after the polynomial margins.
The estimate is on the original marginal with the other
arguments held, importing no derivative bound on a lower
stencil. Multiply Haar by the unused end segments on the
two sides and forget those end segments. This removes
the entire interval with error smaller than each inverse
power after summation, by Graph (3) and the selected-link
estimate of Source §2. In each step all traversals see
the same new variable or its inverse.

The upper products still reading original links are now
only short intervals between a grid vertex and a fixed
polygon vertex inside an $h'$ edge. Indeed $ah'$ tends to
zero, distinct fixed vertices have positive physical
distance, and $2M^{\alpha+\gamma/2}<h'$ eventually.
A vertex interior to a grid edge is on just one such grid
line. Hence there is at most one remaining short interval
per fixed polygon vertex. Intervals at distinct such
vertices are separated in physical units. The graph here
is $W_0$, so there is no additional observation of the
auxiliary descents of Angles §2.

## 5. The single open color

Let the cell side be the largest ternary side at most
$M^\alpha$. All lower transports belong to the abstract
forest of Forest §1 inside these cells. Keep the
**fundamental** products on its edges, reversing before
taking the adjoint where required. A parent edge is an
edge on its endpoints even if its interior shares some
fine links with a different edge. The upper grid vertices
are among these cell roots.

Add each short interval of §4. If its endpoints lie in
different cells it joins two trees. No two such joins
involve the same cell by the physical separation just proved.
If its endpoints lie in the same cell it is the straight
line from that cell's corner to a point on a coordinate
axis. The ternary path to that point consists exactly of
the successive digits on this axis, with no other step.
The interval therefore uses the existing product on the
tree, with inversion as required. This also handles a
periodic cut by the original cell lift, keeping the spin
transition outside the color product. We are left with
functions of products on a forest in either case.

Remove the ordinary path matrix temporarily from the
expression, retaining its terminal index. At fixed original
arguments the remaining physical tensor transforms by
**one adjoint** at that terminal. For the centered term
this follows by transforming the remaining letter with
the whole singlet $U$. For the direct term, detaching the
path leaves the free index of the contracted slot of the
same singlet. Sum the original internal colors before
using this covariance. Any other dependence on the fine
links outside the forest is through gauge singlets and the
invariant output test, for each fixed assignment of the
independent Haar products. The $W_0$ dependence can be
any bounded function of those products and of the short
edges, also jointly with the retained test.

Average a gauge rotation at every site of the forest,
including its roots. At fixed original links the rotation
at one chosen root per component and all transformed
fundamental edges are independent Haar variables. This
is the leaf integration of Forest (1), with the root
rotation still free. Equivalently, fixing all transformed
edges and propagating from a root determines each rotation
as a left and right translate of its root rotation, with
the other factors fixed. Thus the conditional integral
of the single terminal adjoint is zero, since the adjoint
has no invariant vector. All observed edge functions,
including the ordinary transport itself, are held fixed
in this last integral. This is an orbit calculation on the
actual marginal after the long replacements. It uses
neither independence of the original links nor any division
by a conditional vacuum value.

Consequently the remaining term vanishes. The width sums
cost only powers of $1+y$. In (1) one can for example use
$c=\min(1/100,\gamma)$ by taking the prior losses smaller
than the remaining margins in §§2–3. No extra diagonal
subtraction was made. The last rotation is unavailable if
an arbitrary measured output frame is fixed independently
of the singlet reading. Multiple unpaired paths and direct
equation hits are separate questions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
