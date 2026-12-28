# The ordered current–equation incidence with an independent six-run clover

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **fcb94bfa2161585d3a5f3df348a6697047ad6014**.

Use the fitted massless SU(2) adjoint Majorana half-overlap,
periodic gauge links, spin antiperiodic on all four axes,
fixed smooth collar and orientation, zero angle and trivial
imposed center. Keep the positive exponent, every saturation
term and the original single vacuum division. Use the
almost-every-coupling and zero-energy selections and the
[November construction](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, 118–120, Proposition 118.6 and Lemma 118.7,
pp. 954–955) under the hypotheses of the following inputs.
The cutoff limit at fixed selected period precedes the local
period limit.

* [Sites](overlap_joint_currents_sites_dec28.md)
  **34ebae9a8c9042c1402926c2be9c16d449e5fcca**.
* [Joint](overlap_joint_currents_averages_dec28.md)
  **19418ac368518e453f997f8a0937614a54ba0354**.
* [Whole](overlap_joint_currents_probes_dec28.md)
  **489d482a536ee97083e6ef81aaf548cd6744b97e**.
* [Near](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [CPaths](overlap_local_ward_curvature_paths_dec28.md)
  **151334623f3acf48507d995828297f12dbb144bb**.
* [CPairs](overlap_local_ward_curvature_pairs_dec28.md)
  **d822a111342b8fb3abadd5dc4c1e28337bb57624**.
* [Edge](overlap_edge_target_dec23.md)
  **73cfa5305660856a9575bb1f6826729fc9cf01fb**.
* [Matrix](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Modulus](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Breaking](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Parts](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Nested](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [Count](overlap_local_ward_count_dec28.md)
  **6fe99629fe49e47eff333bb7e856a4a6966047c8**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Endpoint](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.

The standalone source and the necessity of the ordered mixed
contact were identified in the
[enlarged Family review, §§1–2, 6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0810983859ac1fa74809c9d54b8213dfa763704e/n1/research/overlap_adjoint_20261205/e16_enlarged_family_20261228/E16-2-enlarged-original-Family-curvature-contact-combined-Ward-scope-review-dec27-final.md)
**b2050e087bfa2035c8dc0e36588921d15e28129f**.
For the critical mixed pairs compare the
[vertex repair](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0810983859ac1fa74809c9d54b8213dfa763704e/n1/research/overlap_adjoint_20261205/e16_enlarged_family_20261228/E16-2-curvature-enlarged-Family-mixed-path-critical-pair-vertex-repair-dec27.md)
**a1a969089a7887484af1d2e0267113de91d3d8e4**.
Here we prove the comparison directly with Sites, including
the true shift at **every fixed extra four- and six-run row**.
The only input from Edge is the definition of the probes.
We do not use its positive mass or its one-axis spin structure.

## 1. The actual mixed entry

Take the separated original currents $U$, spacing $a=a_N$,
ratio $M=a_0/a$, parameter $y=x_N$, period $d$ and output
level $t$ of Sites. Include its whole list of measurements.
Add the independent even rows $Y$ of CPaths (1), with any
positive planes and the actual six runs from each lower corner.
Use distinct square-zero even sources $z_i$ on them, distinct
left odd sources $\epsilon_j$ on the currents and $\xi_k$ on
the equations. The output in Near uses $\zeta$.
Use Sites (1)–(3) with the **first** line of its (2)
also on the fixed extra four- and six-run paths, both
ordinary and equation, whether or not a $Y$ is present.
All other widths and types keep that rule unchanged.
Keep $Y$ on the original fine links throughout.

At a fine site $v$ of a six-run equation its contribution
to the shift in Near (2) is
$a^{3/2}R_v^T C^{-1}\xi_k$ with its original profile and
spin transition. Here $R_v$ transports to that equation's
corner and $C$ is the spin charge matrix. In the current
slot of Parts (1), write $g=g_0$ for the bare coupling,
$h_N,t_N$ for the weights and $Z_N=k_1/(a_N\Lambda_N)$
for the coefficient of Matrix. In the notation of the
enlarged Family review the resulting direction $L_{jk}$
is a six-run curvature row with coefficient
$$
 \begin{aligned}
    \frac{a Z_N}{h_Nt_N}\,a^{3/2} F_p(v)
      &=a^2 d_N\,F_p(v)/g,\qquad
       d_N=\frac{g\sqrt a Z_N}{h_Nt_N},\\
    \lim_d\lim_N d_N&=\tfrac12\sqrt{\text{right side of Modulus (1)}}.
 \end{aligned}                                                      \tag{1}
$$
Here $p=\rho\sigma$, $\rho<\sigma$, denotes an increasing
plane. The $a$ on the right in Modulus (1) is its translation
coefficient, whereas $a$ here is always the spacing.
The limit follows by positivity
and Modulus (1), and the upper and lower bounds at fixed
sufficiently large $d$ follow from Modulus (3).
No collar shift has been put into $g$.

For a component $\mu$ of the full current the spin matrix
multiplying this direction is
$$
 \left\{\frac{\hat u_1}{k_1}\gamma_\rho\gamma_\sigma\gamma_\mu+
       \frac{\hat u_2}{k_1}
        (\delta_{\mu\rho}\gamma_\sigma-
                      \delta_{\mu\sigma}\gamma_\rho)\right\}C^{-1}.  \tag{2}
$$
Use the row spinor test on the left and the equation
spinor on the right in its actual lift. This is Parts §1
with the Euclidean metric, the two orientations in the
half sum for $\gamma(F)$ collected. For $Z_N S$ use
$(1,0)$ in place of the two ratios. Project (2) on the
current index for either projection of Matrix (1).
Use the opposite chirality and the conjugate channel on
reflection. Equation (2) occurs with **plus** in the
coefficient on $\epsilon_j\xi_k$, by
$\theta^T C^{-1}F^T\xi$ in Near (2). This specifies
source order, before the single conversion to field order.

For two $Y$ positions take the connector of CPairs §1
times its (1). For one $Y_i$ and one $L_{jk}$ use exactly
that rule including (1)–(2) here, summing over the six
increasing planes of the latter and restricting the three
tests to the **same site**. Explicitly the entry on planes
$p',p$, before the spin and $d_N$ factors, is the connector
times
$$
     a^4\sum_{\substack{v\\\mathrm{common\ cell\ sites}}}
       f_i(av)f_j(av)f_k(av)\,
       \frac{\mathbb E_0(F_{p'}(v)\cdot F_p(v))}{3g^2}.              \tag{3}
$$
The $f$'s are the corresponding components of the tests.
Use the same diagonal on joint profiles. The dot is
the invariant adjoint metric. Retain the two corner
indices, using its inverse at the input of the connector.
The connector vanishes unless coordinates $3,1,4$ of
the corners coincide. Otherwise it is the adjoint
straight product on axis 2 from the second to the first,
with identity for equal corners. Use it **inside** the
shared graph. The mean in (3) is in the original
unmarked vacuum. Denote by $\Lambda_N$ on the **source
algebra** the sum of these mixed coefficients on
$z_i\epsilon_j\xi_k$ as in the enlarged Family review.
It is distinguished by its three arguments from the
current scale in (1). No four-run, tree or other
equation contributes to this polynomial.

For (3) alone the last factor converges to the diagonal
plane metric times the positive integral of CPairs (6).
The first ratio in (2) tends to one and the second to
zero by Breaking (9). For instance take equal corners,
$p'=p$ and a nonnegative product of tests of positive
integral on one cell. The matrix
$\gamma_\rho\gamma_\sigma\gamma_\mu C^{-1}$ is invertible
between the indicated spin spaces, so suitable components
give a nonzero entry already with $Z_NS$. Its absolute
coefficient in the physical units of Modulus, excluding
the spin, the integral of tests and the plane variance,
has limit $1/2$ by (1). Keep the phase of the original
channel. This is a three-position contact, including when
the one-point curvature mean vanishes.

## 2. Counting through the mixed pairs

Work before multiplying by the new correction. Use the
site expansion of Sites §3 and CPaths §2 with all scalar
positions held fixed. A direct hit uses one distinct
current. Its finite tensor at the site is bounded by
(1)–(2) and the polynomial envelope of the clover in
CPaths. A direct hit from a nested path still has its
own weight $w_{h,X}h^{-2}$ of Sites (7) with $h$ its
side in fine units. Only for a fixed extra cell can
one replace the inverse square by a constant times $a^2$.
All unhit currents and local slots obey Sites (5).
At each retained level include its vertices in the fixed
ends as in Sites §3. Include also the finitely many
extra corners. A $Y$ endpoint transforms at its actual
clover, so it gives no other exposed root. The same
holds for a direct hit, since its physical clover is
contracted there. Sum root weights by the rotation
and counting argument of Sites. The endpoint test
of CPaths §2 applies with the unhit currents expanded
only in the errors smaller than any prescribed power.
In particular the witness conditions are independent
of the unhit positions and local directions.

Allow fixed powers of $1+y$ and arbitrarily small losses
in powers of $a$ in the following counts. Regard a $Y$
or a direct equation hit as a path carrying just the
inverse square, an ordinary direct hit also carrying $a$.
All these paths have side at least $M^{3/4}$ eventually.
All other paths have at least the half power of Sites
(7). For an arrow towards the fixed list or towards a
different path, deletion at indegree zero costs at most
$C a^{5/4}$ in the first group and $C a^{3/8}$ in the
second, by Sites §3. A cycle having $p>0$ vertices of
the second group costs at most $C a^{p/4}$, since only
arrows into rays can lose the quarter power. With no
such vertex and length $b\ge3$, (4) of CPaths bounds
the cost by $C M^{-3(b-2)/2}$. At length two the cost
is bounded before using any gain. Two direct hits are
excluded by separation except for the seam estimate
Sites (8), and an ordinary direct hit has its extra
$a$. Thus the only configurations requiring analysis
are disjoint reciprocal pairs of $Y$'s and of a $Y$
with a direct equation. All gains apply to the whole
list by using the bounded costs on the other cycles.
An unpaired local entry or a further raw output hit
has the gain of Sites (5) independently of these counts.

In any remaining pair the two endpoints are within
$10D_*$ in fine maximum distance, $D_*=\lceil y^6\rceil$.
Indeed their two small cells admit a common lift as
in CPairs (2), and the two inequalities follow from
monotonicity. The converse follows from the two terminal
ends. Summing pairings counts the same positions more
than once only on a union containing a connected group
of at least three nearby ends. At fixed roots, with
$b$ ends in such a group, the first site has at most
$C h_{\min}^4$ choices at the smallest side and the
remaining choices are polynomial. The inverse squares
give the same $M^{-3(b-2)/2}$ bound. Thus one can sum
the allowed disjoint pairings once each, independently
of the positions in all other pairs.

## 3. A reciprocal pair with a direct hit

On these pair lists remove a mismatched scalar ray first,
by Sites §4. Its exceptional measure is independent of the
grid positions. Indeed the polynomial number of additional
grid lines cannot cover the distinct middle lines of Count
§3. Sum the bounded pair counts at each exceptional scalar
placement. In the other terms identical scalar rays cancel
with the stated spin transition. Remove nonaxial polygon
representatives by the same signed comparison as Sites §4.
All remaining products at fixed positions have polynomially
many straight runs. Exclude the bounded clover windows on
each use of Source §2, also for a consumed current. The
unhit currents can again be expanded for those errors alone.
On every excluded set of sites use Sites (5), with no local
directions, on the unhit rows. The prescribed geometric
exclusions below do not use their positions.

Fix all pairs but one. Write $v$ for the $Y$ site and $w$
for the struck site, $|v-w|_\infty\le10D_*$. Take
$P=\lceil\beta_{\rm bare}^{14}\rceil$ as in CPaths.
For another six-run row, including a direct hit of that
type, the three cases of CPairs §1 apply unchanged.
At unequal spatial coordinates the two final time lines
differ. At equal spatial coordinates and unequal time the
penultimate lines in direction 1 differ. At equal sites
the common segment gives the adjoint contraction with
coefficient $1/3$. On cancelling the common suffix, the
last different corner coordinate in order $2,3,1,4$
leaves a single available line unless it is 2. The
result is exactly the stated connector with its **local**
clover product. For a four-run hit the penultimate
first-axis line of the $Y$ at time $v_4-P$ is available,
since the first-axis line of the other path lies at its
corner time. The strips of width $3P+40D_*$ on either
fixed cell and coincidences with fixed parallel lines
cost $C a(1+y)^C$ as in CPairs. Keep the polynomial number
of nearby offsets. Thus
there is no four-run entry.

For a nested hit of side $h\ge M^{3/4}$ use
$B=3^{\lfloor\log_3(M)/4\rfloor}$ of Nested §4. Discard
$6B+20D_*$ layers at the initial time and first-coordinate
faces of the six-run cell. On its earlier time line
use the interval from $v_4-4B$ to $v_4-3B$ with
first coordinate $v_1-P$. All time steps of the tree
at places below $B$ are in its final $B-1$ steps
of time. Since $10D_*<B$ eventually, they cannot
meet this interval even at different sites $w,v$.
All earlier time steps in the tree have first coordinate
divisible by $B$. The period and the tree corner are
divisible by $B$. Discard $v_1-P$ divisible by $B$
and every coincidence with the first coordinate of
a fixed parallel run. Else the six-run interval has
a free stretch of length $D_*$ and its adjoint integrates
to zero up to the Source error.

Here the volume count must be in the **variable tree
cell**. At fixed root and fixed offset, the number of
excluded sites is at most
$$
  C(1+y)^C\big(h^3 B+h^4/B+h^3\big).
$$
In fact each fixed strip intersects at most its thickness
many layers of the translated cell, up to a constant
number of period translates. One residue class meets at
most $1+h/B$ layers. Thus after both weights the cost,
apart from the polynomial, is at most
$$
               C a^2 h^2(B/h+B^{-1}+h^{-1})\le C_d M^{-1/4}.       \tag{4}
$$
Use the fixed-root sums of §2. This leaves a positive
power uniformly in the two original counting budgets.
There is no inverse logarithmic error being multiplied
by the number of possible roots. A nested path at a
smaller side cannot hit a current in Sites (2).

The same counts hold with any earlier pair replaced
by its connector and its scalar stencil. All restrictions
on that pair can be removed at the same cost on its
marginal. After the finite iteration we therefore
have exactly the indicated possible pairings, now
each with its own local scalar average. Restore the
nonaxial products as in CPairs §1. A local paired
average has site weight $a^4$ and polynomial envelope.
Its center is summed over the prescribed intersections.
Use Joint (2) to replace it by the sum of its own
unmarked means, one at a time. This works in the
presence of the remaining actual scalar forms, whose
pointwise envelope is polynomial. It also works with
the finite additional corner products in the measured
graph. In (2) of Joint use the bounded numerical site
weights, after factoring out the fixed $d$ and the
polynomial envelope. There is no estimate on the
absolute site sum of a solitary $Y$ here.

## 4. Comparison and inversion

For each choice of disjoint mixed triples and pure $Y$
pairs the remaining unhit currents occur with the
whole scalar polynomial of Sites (1) on the remaining
elementary labels. Its original signs are those of the
coefficient on the complement. Use Sites §4 and Joint
(1) with the previously adjoined connectors inside the
same measured graph. The finite entries (3) are bounded
at fixed data by CPairs (6) and (1)–(2) here. All remaining
power errors are at most $C a^{1/10}$ after the small
losses, using (4), the $1/5$ of Joint (2) and the
other bounds of Sites. This argument applies to every
restricted list. In particular the terms with no mixed
triple have the unshifted comparison of Sites (4) with
the entire $Y,Y$ pair polynomial included in the
measured factor.

Use the following finite operation **at this separated
stage**. Multiply the insertion polynomial just used
by $\exp(-\Lambda_N)$ on its source algebra. For a
list $S$ the coefficient is
$$
   \sum_{\substack{\pi\\\mathrm{disjoint\ mixed\ triples\ in}\ S}}
      (-1)^{|\pi|}\operatorname{sgn}(\pi,S)
       \left(\prod_{\substack{B\in\pi\\\mathrm{triples}}}
                      \Lambda_N[B]\right)
       [S\setminus\textstyle\bigcup\pi]\,
                   \text{(insertion before multiplication)} .     \tag{5}
$$
The sign restores the specified order from the ordered
blocks followed by the remaining labels. Each block
is even, hence its order among the other blocks is
immaterial. The factorial is cancelled by their orders
in the exponential. Formula (5) uses the **restricted
insertion**, with Sites (2) applied to its own current
list. On joint tests one applies the actual diagonal
and sum to that test, keeping the other arguments.
There is no need for a product test in (5).

In the comparison a given nonempty set of mixed triples
has coefficient $(1-1)^{|\pi|}$ after (5). Indeed the
choice of triples taken from the exponential and from
§3 has exactly the same remaining pure pairs, unhit
physical marginal, finite means, connector products
and total permutation. The empty choice remains.
Consequently for $\nu_q(U)$ of Sites on this enlarged
and corrected list and $\mathfrak m_N$ including all
pure $Y,Y$ pairings of CPairs (1) inside the finite
graph image, the result is
$$
 \boxed{\displaystyle
   \|\nu_q(U)-\operatorname{sgn}\,\mathfrak m_N\otimes\nu(U)\|_{\rm TV}
           \le C_{q,t,d,U} e^{-c y^{1/5}\log y}.}                  \tag{6}
$$
Here $\nu(U)$ is the same centered physical marginal.
Keep both output species and every supported auxiliary
conversion as in Sites (4). The proof used bounded
products under the graph image. It is valid on adjoining
a connector and subsequently projecting it out. When
there is no $Y$ this also proves (6) with the extra
four- and six-run paths left unmasked.

The inverse first multiplies by $\exp(+\Lambda_N)$,
including the same ordered sign and the same graph.
Then invert the designated arrays of Sites §1 on the
remaining lists. No commutation with a general field
substitution is required. In particular (3) returns
with the positive source sign on the inverse, while
a pure $Y,Y$ entry has never been deleted. The
unconverted contacts on a concentrated local or
shrinking equation row need no separate limit in
(6). For the pure $Y$ factor the selected limit after
physical comparison is CPairs (7)–(8), with the
common connector, original quadrature and all the
prescribed plane and spin choices.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
