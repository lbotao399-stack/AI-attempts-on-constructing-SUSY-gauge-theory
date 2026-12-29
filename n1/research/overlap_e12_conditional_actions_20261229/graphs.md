# A finite test for moving measurements on each fixed graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Ray proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/46622d59faa4cd044486d96bc945b4dd98f239e8).

Use [Replacement §§1–3](replacement.md) and the assumptions
and original limits there. At fixed $d$, consider any fixed
degree of the measured coefficient, unvaried or with one
of the individual variations. Allow deterministic changing
square rows at this degree, with the original width and
profile conditions. Use the fixed observation $W_0$ of
[Basic §§1–3](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md).
This note gives compactness and a convergence criterion
**in total variation**. It also gives tests that require no
further selection in the diffuse case of [Roots](roots.md).

## 1. What is resolved

At first leave fixed-width gauge averages out of the
comparison. Include their grid links in the observed graph
and restore their fixed bounded functions at the end.
Replace each shrinking gauge average by its actual scalar
mean as in Basic §3, at vanishing error. Indeed the error for
one shrinking average above the moving threshold tends to
zero in Haar square norm by the stencil variance there.
Below the threshold the comparison already has the unmarked
mean. Use the higher moments of Roots §2 and Hölder on the
other entries. This works also with changing square data.
Use the selected stencil laws for convergence of those
scalar means. Likewise at first withhold the final Borel
test. Deterministic coefficients of the rows are as in
Replacement. We make no compactness assertion for a sequence
of arbitrary varying bounded multipliers on an observed
edge.

Resolve a finite family of coordinates $w=(w_1,\ldots,w_m)$
by subdividing on the finest fixed grid and on the fixed
polygon lines, as in
[Sewing §3](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md).
Use one coordinate per distinct nonempty axial subinterval
and per distinct nonaxial representative in the original
prescription. Include the common endpoint corrections of
the latter as prescribed. Inversions, repeats and products
are functions of these coordinates. Keep any extra axial
subinterval of just one bond. The original stabilization
fixes this finite incidence pattern. The graph may be
enlarged to observe these coordinates first and then
projected.

The base law on $w$ under the fine product Haar measure
is product probability Haar. For each nonaxial
representative choose one private fundamental bond in
an interior run disjoint from the other representatives
and the fixed grid. The choice exists by
[Graph §3](../overlap_adjoint_20261205/overlap_microscopic_marks_graph_dec26.md)
with the prescribed ties. For each axial subinterval choose
one bond in that interval. First replace the private
nonaxial bonds by the corresponding **full products** as
integration variables. Each is read once in its product
and no other such private bond occurs there. At fixed
remaining bonds the change is a left and right product
and possibly inversion, preserving Haar. Next change the
axial bonds in their disjoint intervals, again preserving
Haar. This is a triangular change of integration variables
on the comparison law. A nonaxial path may have read one
of the chosen axial bonds. It need not avoid it.

## 2. Bounded degree of a marginal density

At each fixed assignment of widths and roots in a
comparison term the only additional link entries are a
fixed number of adjoint connectors of Tree §3 and the
birth versions of those same connectors. All are straight
or a ternary descent between roots. A connector traverses
any specified bond a bounded number of times independent
of its number of turns, by monotonicity on the chosen
lifts. The same bound holds for a nonaxial representative,
including its bounded number of endpoint runs. Reversals
act by transposes in the real adjoint.

Solve the two changes of §1 in reverse order. An axial
pivot is a word containing just one occurrence of its
assigned $w_i$ or inverse. Each private nonaxial pivot
is a word containing its own $w_i$ or inverse once and
at most a fixed number of occurrences of any one axial
pivot. These bounds hold before any link averages.
In a connector any particular $w_i$ thus occurs at most
$B$ times, with $B$ depending only on the fixed graph
and lift bounds. For instance with at most $b_0$ visits
per path per bond and $m$ coordinates, take
$B=b_0(1+m b_0)$. Long intermediate products independent
of the pivots enter only as coefficients.

Consequently if at most $k$ connector factors occur,
the marginal comparison on $w$ has a density in
$$
  V=\bigotimes_{i=1}^m\operatorname{span}_{\mathbb R}
  \{1,\ \text{products of at most }kB\text{ entries of }
                                      \operatorname{Ad}(w_i)\}.    \tag{1}
$$
For complex data take its complexification. This conclusion
survives the finite sums over **all** roots and widths,
and integration of all the remaining links. No bound on
the sum of the absolute coefficients of the expanded
polynomials is needed. At fixed cutoff the sums are
finite. The same result holds on absolute row tails by
closure of the finite-dimensional space. This argument
is on the comparison law, after the individual tangent
and contact estimates. It does not condition an unaveraged
Majorana density on a bond of a short subinterval.

## 3. The test and compactness

Use any real Haar-orthonormal basis $v_l$ of (1), dropping
dependencies. All basis functions are bounded and
continuous. Write $\lambda_N$ for a scalar component of
the marginal measured comparison before restoration of
the fixed gauge functions, with product Haar denoted by
$H$. Put
$$
   a_{l,N}=\int v_l\,d\lambda_N,\qquad
                \lambda_N=\sum_l a_{l,N}v_l\,dH .                  \tag{2}
$$
The coefficient bound of Roots §§1–2 and the fixed local
and ray bounds give a uniform variation bound. Thus the
finite coordinate vector is bounded. For two cutoffs
on the stabilized incidence pattern,
$$
 |a_{l,N}-a_{l,N'}|
   \le\|v_l\|_\infty\|\lambda_N-\lambda_{N'}\|_{\rm TV},\qquad
 \|\lambda_N-\lambda_{N'}\|_{\rm TV}
   \le\sum_l |a_{l,N}-a_{l,N'}| .                                  \tag{3}
$$
The second inequality uses $\|v_l\|_1\le1$.
[ProbeSpace.lean](ProbeSpace.lean) checks the linear
reconstruction and distance argument. Hence convergence
of the finitely many numbers on the resolved graph is
equivalent to variation convergence there. Restoring
fixed bounded gauge functions and projecting to a
smaller graph are bounded operations. The same test
suffices after either operation. Necessity in (3) refers
to the resolved density.

Here are the precise applications.

1. Along any sequence at fixed $d$, every countable
   collection of such moving data, fixed graphs, degrees,
   charge substitutions, choices of marks and sublists
   has a **common further subsequence** with variation
   limits of all the measured factors. Apply finite
   dimensional subsequence selection to (2), then
   diagonalize. The coefficients for restrictions and
   repeated arguments retain their exact relations,
   since consistent projections on each list are
   continuous in variation. On a specified sequence no
   further extraction is needed when (2) already converges.
2. Use the retained physical prescription with its
   original diagonal. Include every chosen finite row
   and data bound in it. The limiting measured factor
   multiplies the physical marginal of Basic §4 with the
   original sign. Indeed Replacement §3 has vanishing
   errors, and the two comparison factors are bounded
   in variation, with the physical one converging in
   variation on the specified slots. Telescope their
   product measures. This gives convergence before any
   common bounded graph and history test. Completed
   rows and joint profiles with uniform absolute tails
   pass by the truncations of [Descent §4](descent.md).
   The separate substitutions satisfy the same relations
   as in that note. Probes §2 implements the needed
   covariance tests without a new physical selection.
3. On prescribed local period tests use the original
   stabilized fixed-graph and row limits when they
   apply. The further subsequence claim here concerns
   the cutoff at fixed period. It does not assert
   convergence of arbitrary moving arrays through the
   local period limit.

## 4. When the graph tests reduce to numbers at common roots

Suppose that for each relevant moving pair at least one
of its rows has maximum root mass tending to zero as
specified in Roots §4. Use the adjusted weights for
each birth pairing. Keep any fixed rows with their
fixed-graph connectors. If a row is completed by a
uniformly small tail, first truncate it in these rules.
By Roots (8) replace each such moving pair by just
its full deterministic root diagonal in the entire
coefficient, at vanishing variation cost. If those
deterministic scalars converge for the prescribed
profiles, including the charge profiles on active pairs,
the measured factors converge on the same sequence.
The other fixed entries have the original limits.
There is no angle or phase selection hidden in this
criterion.

For example the smooth shrinking extra cells of Roots §4
give the fourth-power integral rule on selecting the
width ratios. For a mixture with a fixed positive width
the paired shrinking row has zero limit. These statements
hold jointly with the same ray, tree, local and fixed
extra observations and with the shifts in Replacement.
For a concentrated moving root the final example of
Roots §4 shows why one cannot always drop the graph
part of the test. Even convergence on the empty graph
can fail if, for example, a clover and its coincident
partner have a product of weights alternating between
$1$ and $-1$ and a nonzero common integral. Compactness
does not turn that sequence into a convergent one.
