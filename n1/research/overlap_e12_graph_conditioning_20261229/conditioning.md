# The actual conditional coefficient and the original vacuum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/65f1dab44d68e0795e32594a45d3216d77240772).

## 1. Uniform lower bound

Use [Space](space.md) with a fixed resolved graph
$x=(w,z)$ and Haar law $dx$. Let $d\omega_N^x$
be the graph image of the original gauge and Majorana
vacuum after the common division, with no extra
observation. In the notation of
[Variation §1](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md)
take the empty original list, zero output sources
and integrate any appended conditional draws. This
is the actual original vacuum, with mass one. There
is no graph weight included in $dx$.

For this coefficient one can take degree zero in
[Passage §2](passage.md). Indeed there is no extra
path multiplying the private product. In the
long-coordinate inversion $P$ is then just averaging
in all those coordinates. At a free short endpoint
the original vacuum is invariant under the fine
gauge rotation by a change of variables in all
incident links and their spin-color slots. Adjoints
preserve the Berezin orientation and Haar is invariant.
Thus take $K_i=1$ in [Inversion (2)](inversion.md).
The image of $P\omega_N^x$ by that averaging is
constant in the long variables and uniform on the
short ones, regardless of its initial short marginal.
Its mass is one. It follows from Inversion (1)–(3)
that the vacuum has density $v_N$ with
$$
          \|v_N-1\|_{C^r}\le C_r e^{-c_r y^{3/2}},\qquad
                    \tfrac12\le v_N\le\tfrac32                    \tag{1}
$$
on the entire resolved graph beyond the fixed onsets.
It is real in the given orientation. This is a lower
bound after integration over the other links. At a
single configuration the original vacuum Pfaffian
can vanish. Its reciprocal is never used.

In fact a coarser observation obtained by a graph
map has density between $1/2$ and $3/2$ with respect
to the image of $dx$, almost everywhere. Apply the
bounds in (1) to inverse images of measurable sets.
For example the coarser named graph need not have
a density with respect to a product treating a repeated
coordinate as two variables.

## 2. Which elementary coefficients can be conditioned

Let $d\mu_{K,N}^x$ be the actual **unvaried** measured
coefficient with elementary list $K$ and graph exposed,
no physical insertions or additional history requested.
As before work on the independent deterministic rows
and take any graph-dependent Borel multipliers last.
Keep the shared ordinary births, corrected equations,
noiseless alternatives, clovers, the four- and six-run
paths, rays, local columns, shrinking averages and
both square budgets of
[Measured §1](../overlap_adjoint_20261205/overlap_gap_ward_measured_dec27.md).
Positive-width gauge factors are external graph
multipliers. A shrinking gauge stencil here can be
bounded and invariant with the conditions of
[Widths (1)](../overlap_adjoint_20261205/overlap_division_widths_dec25.md).

We check Space §2 for this coefficient.

* At zero output, [Shared contacts (1)](../overlap_adjoint_20261205/overlap_joint_schedule_contacts_dec26.md)
  gives the corrected mixed form, birth form,
  ordinary self form and the centered occupied
  polynomial on the original ordinary rows.
  The equation self form is already canceled.
  Expand at the degree of the given coefficient.
  Use the same exterior order and lifts for every
  mixed and unpaired position. There are a bounded
  number of original coordinates in each term,
  even if the number of available sites increases.
  The empty retained coordinate of $\rho_{I,t}$
  implements these original centered slots.
  All coincident and compulsory terms are included.
* The sum of numerical costs is at most a fixed
  power of $1/a$. One can even count all microscopic
  indices of each of the boundedly many factors.
  Each site index costs at most $(d/a)^4$, each
  width index at most $1+\log_3(d/a)$, each path
  length at most $C_d/a$ on the bounded lifts.
  The prescribed cell weights, units and inverse
  coupling are bounded by fixed powers of $1/a$.
  For unit square rows use Cauchy–Schwarz or bound
  a single coordinate by the inverse square root
  of its diagonal weight. The width and counting
  weights of Schedule §5 are powers of sides,
  $a$ and fixed constants. This rough estimate
  is only used for the exponential error. The
  leading estimate will use the original two square
  bounds. The bounded site stencils and fixed local
  columns of [Table §§1,4](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md)
  use the indicated fixed windows.
* Use [Transfer §§2–3](../overlap_e12_weak_graph_derivative_20261229/transfer.md)
  and the trajectory rules of
  [Cuts §§1–5](../overlap_e12_individual_fermion_rays_20261229/cuts.md).
  On a long straight stretch each lifted monotone
  traversal meets the line in one interval per
  lift. Split at the ends, including those of
  shared birth paths. A bounded number of fixed
  stencils on shrinking scales leaves a long
  stretch away from its bonds. On a nonaxial
  representative choose one of the private
  interior runs of Transfer §3, avoiding the
  further straight runs there. This gives the
  required adjoint degree bound with the same
  resolved argument on every repetition.
* Under a fine vertex rotation at a free short end,
  internal indices cancel and every exposed color
  gives at most one adjoint or its inverse. In
  particular a local frame transforms according
  to its actual color rule, including the convention
  at rank loss. A sum with varying roots splits
  according to which endpoints are at the vertex.
  This has uniformly bounded representation degree,
  by the same orbit check as in
  [Weak action §2](../overlap_e12_weak_graph_derivative_20261229/weak.md).
  Invariant averages require no additional degree.

The same check works for an **unvaried substitution**
at an elementary mark prepared as in
[Replacement (1)](../overlap_e12_conditional_actions_20261229/replacement.md).
It uses the entire new stack with all complementary
measurements. There is no differentiation of a Borel
coefficient in this check.

## 3. Conditional coefficient

Write $p_{K,N}$ for the resulting density and define
$$
                u_{K,N}(x)=p_{K,N}(x)/v_N(x).                     \tag{2}
$$
Equivalently it is the Radon–Nikodym derivative of
the original measured coefficient with respect to
the original vacuum graph measure. The single common
normalization cancels in this ratio of graph densities.
A signed or odd source is read as a coefficient of its
own undivided integral. We do not condition an ordinary
probability expectation of a per-configuration inverse.
In particular a saturated contribution at a zero of the
Pfaffian remains in the numerator.

By (1), product differentiation and induction on
$r$ in $v_N v_N^{-1}=1$, the function $v_N^{-1}-1$
has $C^r$ norm at most $C'_r e^{-c'_r y^{3/2}}$.
[Space (2)](space.md) gives
$$
 \|u_{K,N}\|_{C^r}\le C_{r,V}\|\mu_{K,N}^x\|_{\rm TV}
                                  +C_r e^{-c_r y^{3/2}} .          \tag{3}
$$
In particular these functions are uniformly bounded
on the selected tail at fixed period and row bounds
by Schedule §§2–5, [Frames (1)–(3)](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md)
and [Local tangents §2](../overlap_adjoint_20261205/overlap_local_tangents_dec29.md)
with [Action §§1,4](../overlap_e12_individual_fermion_rays_20261229/action.md).
When the actual measured coefficients converge in
variation on the resolved variables, they have limits
in the fixed finite span of Inversion and $u_{K,N}$
converges to the same density in every prescribed
$C^r$ norm. For tests specified only on a coarser
graph use pullback and integration. This use does
not require convergence of the finer coordinates
along a sequence with changing subdivisions.

For a fixed finite sum first keep each deterministic
row independent. Disjoint expansions with summable
absolute costs on the same graph are taken after
(3). The geometric and degree bounds in the error
are fixed for that domain. For example if $K'$ is
obtained by truncation of one square row, apply (3)
to its tail in units of the larger discarded square
norm. At the finite cutoff the discarded row is
admissible after normalization, or zero. This
multiplies the **entire** estimate by the discarded
norm. Telescope on the other positions as in
Schedule §5. No approximation by a nonsummable
list of unrelated graph coefficients is asserted.

The constant coefficient is $u_{\varnothing,N}=1$.
For any test $Y$ on the resolved graph one has
$$
       \int Y u_{K,N}\,d\omega_N^x
                          =\int Y\,d\mu_{K,N}^x.                   \tag{4}
$$
It holds also for $Y$ integrable in $dx$, by (1)–(3).
For the named graph the conditional coefficient
with respect to that smaller observation is the
conditional average of (2) using the vacuum law over
the fibers. This is a statement about the actual
graph map. The measured coefficient at two joint
positions generally differs from the product of
the two individual coefficients in (2).
