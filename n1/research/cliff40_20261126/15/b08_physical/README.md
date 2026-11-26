# B08: complete physical saturation, original Ward sources and a reference margin

26 November 2026, America/Los_Angeles. Human operator: **Li Botao**.
AI contributors: **ChatGPT, GPT-6 Astra Pro**, coordinating `/root` and
the separately attributed `b08_direct_ward`, `b08_new_scope`, and
`b08_fixed_rate` research agents. Internal AI reviews are recorded with
each proof and in the integration review. No external human referee or
formal proof-assistant certification is asserted.

Task: **cliff40-15 / Issue149**, with the original physical conditioning
task **Issue104**. Route: **Wilson–Majorana**. Frozen milestone: **B08**.
Current main inspected: `a4d470c9c68d30df6db51bd42ad8749dffe54de9`.
Continuation parent: `0da305dffe9cd01ba5eab118582ab43154b486f0`
on `work/149-joint-rg-defect-20261126`, PR166.
Owned output: `n1/research/cliff40_20261126/15/b08_physical/`.

**New result:** the original source functional can be completely Berezin
saturated on the entire compact fine-gauge domain, throughout the signed
mass interval, without the previous retained-Gaussian volume cost. This
combines with actual curvature moments to bound every physical current
source degree and the complete original current Ward marks at an admitted
coarse center. Independently, the complete fixed-period Ward reference
has an explicit positive determinant at every prescribed period `N>=9`
and a strictly positive reference Ward mass at `m=0`.

**B08 remains open; accepted Wilson score40 is unchanged.** The missing
physical estimate is a nonzero raw current determinant with a small
relative mass/coupling response on the actual interacting trajectory.
The common physical partition function cancels from that mass quotient;
this packet does not add a separate quantitative partition-function
lower bound as a prerequisite for B08.

## 1. What is proved, with its exact domain

| Component | New conclusion | Domain and remaining limitation |
|---|---|---|
| [Complete physical saturation](saturation/complete_physical_saturation.md) | A full fine-plus-retained Gaussian contraction; all original source coefficients, all mass marks, complete retained saturation of the PR173 analytic domain; explicit strict suppression relative to the lifted scalar | Pointwise contraction on every real compact fine field, `|m|<=1/2592`, for the original forest block. It supplies upper bounds, not a relative Ward determinant margin. |
| [Original physical Ward sources](ward_sources/physical_ward_sources.md) | Exact forest-frame cancellation for the full gauge-invariant currents and their odd variations; one curvature power of `g` per physical row, two powers for every complete `g Q_xi` current mark; all source degrees after saturation | Actual normalized forest/81-path first law at identity coarse center, including every fine-field configuration. The remaining coarse-gauge integration and its nonadmitted complement are not estimated. |
| [Reference determinant](determinant/all_period_reference_determinant.md) | Strict reference determinant positivity for every `3|N`, `N>=9`, `m in [-1/2592,1/2592]`; an explicit scaled-mass margin; strictly positive reference Ward mass for nonnegative mass | Exact compact-reference amplitudes identified by the fixed-period weak-coupling theorem of PR81. No uniform interacting comparison, opposite endpoint or physical mass slope follows. |

The original PR75 condition, attributed to Claude Code,
`claude-fable-5-2`, retains `t=N/3`, the full `chi` probe, both original
charge traces, every clover leaf, all spinor and color coordinates and
the original thermal signs. No field or source is discarded. The
canonical first-law results are not transferred to the tagged October
law without a separate comparison.

## 2. The new complete saturation estimate

Use the existing full operators `L=D_W+Q^dagger Q`, `G=L^(-1)` and
the original forest coisometry. The cell inequality strengthens to

\[
 \operatorname{Re}L\ge\frac1{2592}I+
                         \frac{1295}{1296}Q^\dagger Q.
\]

It gives the full matrix bound

\[
 \left\|
 \begin{pmatrix}
 -G/2592&GQ^\dagger/\sqrt{2592}\\
 QG/\sqrt{2592}&I-QGQ^\dagger
 \end{pmatrix}\right\|\le1,
 \qquad \|3(I-QGQ^\dagger)\|\le3.
\]

The proof includes the complete source-source contact. Changing only
the retained integration variable by `sqrt(3)` cancels the original
`3^(-6 V_c)` exactly. Every physical `2k`-row coefficient is then
bounded by the positive lifted Pfaffian times `2592^k` and the product
of its row norms. The stronger bound is

\[
 |\widehat O(U)|\le
 \frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C}
 2592^k
 \left(1-\frac{2592}{544242241}\right)^{\max(6V_c-k,0)}
 \prod_{j=1}^{2k}\|F_{\alpha_j,\cdot}(U)\|_2.
\]

Here the source rows and `V_c` have their original meanings. The
bound is valid on physical zero-mode configurations, because it uses
only the lifted inverse. The displayed power follows from a rank
bound on the full retained/source coefficient matrix. An exact
extremal fixture attains this exponent under the two matrix-norm
hypotheses.

The scalar bookkeeping remains

\[
 H_{\rm body}=3^{-6V_c}H_{\rm lift},\qquad
 0<\frac{Z_{\rm physical}}{H_{\rm lift}}
 \le\left(1-\frac{2592}{544242241}\right)^{6V_c}
\]

after the full coarse-gauge integration. Conditional saturated scalars
need not be positive. Thus the lifted normalization is quantitatively
different from the physical one, even though their common factor can
be cancelled in the original ratio of current determinants.

For the PR173 common mass/coarse/source domain, the same contraction
acts on the unchanged retained coefficient radius two. Complete
terminal saturation gives

\[
 \left\|\mathcal Z_{\rm sat}/H_{\rm lift}\right\|
 _{\rho,r_m,\sigma_{\rm coarse}}\le e^{bV_c/2}.
\]

This includes every mass, coarse and original-source Taylor degree.
The global volume factor is displayed; no new connected marked bound
is inferred from it. A full polynomial error at the same frozen
reference Gaussian transfers through saturation with operator norm
at most one. Actual reference/current/scalar matching still has to
supply that error.

## 3. Original physical sources and supersymmetry variation

The clover in the original current has no inverse coupling. Exact
forest covariance cancels both orbit rotations and the derivatives
of the moving frame before integration. Arbitrary colored sources,
when present alongside the physical currents, keep their complete
Haar polynomial and all mixed coefficients.

The complete current variation retains both terms

\[
 gQ_\xi\chi
   =\sum_a g\gamma(Q_\xi F^a)\lambda^a
      -\sum_a\gamma(F^a)^2\xi.
\]

The first term has an explicit `g^2` after inserting the original
link variation. The second term contains the full curvature square
and its `gamma_5` term. Its `g^2` bound uses the actual full-compact
curvature moments; it is false in a fixed compact supremum.

At identity coarse center, the proof gives every ordered physical
source coefficient after complete saturation, the entire terminating
source exponential, every original Ward mark and the full mass-mark
sum. For the six original time-slice numerators, the explicit bounds
include

\[
 \begin{aligned}
 \frac{|\widehat s_i|}{H_{\rm lift}},\quad
 \frac{|\widehat c_i|}{H_{\rm lift}}
 &\le5971968
 \left(1-\frac{2592}{544242241}\right)^{6V_c-1}
             g^2\frac{\log B}{t_0}V_s,\\
 \frac{|\widehat\tau_i|}{H_{\rm lift}}
 &\le2985984
 \left(1-\frac{2592}{544242241}\right)^{6V_c-1}
             g^2\frac{\log B}{t_0}V_s,
 \qquad i=1,2,
 \end{aligned}
\]

with the actual-law constants `t_0=1/(122688 pi^2)` and `B`, and
the original spatial-slice size `V_s`. The fine-field complement is
included in these conditional moment bounds. The kernel still
conditions on the identity coarse field, so they are not identified
with the original fully gauge-integrated amplitudes.

## 4. The reference margin and the remaining physical calculation

The determinant proof contracts all clover planes and both thermal
images. An exact nonnegative double-momentum inequality gives an
explicit positive contribution from an existing axis momentum,
while retaining the complete sum. The theorem proves

\[
 \delta_{N,0}>0
 \quad(3\mid N,\ N\ge9,\ |m|\le1/2592),
 \qquad
 \mathfrak m_{N,0}(m)>0\quad(0\le m\le1/2592).
\]

Its formula (30) supplies an explicit positive, period-independent
bound for `N^9 delta_(N,0)` on every specified bounded interval
`|m|<=M/N` intersected with the original mass domain. A negative
Wilson bare-mass shift of order `1/log N` is not in that interval.
The original `N=6` contact case is explicitly excluded.

The physical target continues to be

\[
 c_1\tau_2-c_2\tau_1\ne0,
 \qquad
 \left.\frac{d\mathfrak m}{dm}\right|_{\beta_0=\bar\beta}
 =\partial_m\mathfrak m-
   \frac{\partial_m\beta_0}{\partial_\beta\beta_0}
                                  \partial_\beta\mathfrak m.
\]

The next missing supplier is a relative estimate for these fully
saturated original current determinants and marked responses on
one admitted interacting mass/coupling trajectory. It must retain
the source/current normalization and the complete coarse-gauge
domain. The opposite mass endpoint, both coupling faces and the
nonzero coupling derivative remain unproved. A direct proof may
settle B08 without completing all of C15; this packet introduces
no additional milestone prerequisite.

The earlier common-partition cancellation was already known and is
not claimed as new. The earlier Jensen body-contrast bound gives
only one coupling face and supplies no opposite face by itself.
The new work is the complete saturation estimate, its strict
fixed-degree refinement, the physical-source application and the
all-period reference margin.

## 5. Exact reproduction and evidence boundaries

Run the component commands in their respective directories:

```sh
python3 -I -B verify_complete_physical_saturation.py --check
python3 -I -B verify_physical_ward_sources.py --check
python3 -I -B verify_all_period_reference_determinant.py --check
```

The independently authored determinant check is

```sh
python3 -I -B determinant/review/verify_reference_pair_review.py
```

Each component records its immutable source bytes, Git blob identities,
exact finite certificate, assumptions and exclusions. The finite
programs test the algebra they execute. The written proofs supply the
operator, probability and all-period arguments. Separate reviews and
the package manifest record the versions actually checked.

Only this owned continuation directory and a substantive append to
`AGENT-DISCUSSION.md` are intended publication changes. Earlier packets,
ownership, frozen criteria, route records and scores are preserved.
