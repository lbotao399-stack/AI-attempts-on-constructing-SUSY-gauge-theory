# Marks on every measured argument in a physical reading

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e32dbea65a30f50886f46bf3072b7adeb596136d).

## 1. Coefficients at fixed and shrinking widths

Use [Chain §§1–3](chain.md) throughout. Work at fixed
period $d$, fixed late retained level $t$, before applying
the bounded physical operations there. One integrated
reading on the prescribed graph will then be a bounded
functional of this coefficient measure. We will need
uniformity even for rapidly changing row profiles in the
two square budgets.

At a positive fixed width include the entire gauge
dependence in the **joint** coefficient of the fixed
graph. Use the actual resolution of that graph.
At a shrinking width use a gauge observable of
[Widths (1)](../overlap_adjoint_20261205/overlap_division_widths_dec25.md)
with the smoothness of Chain §1,
$$
    B=(ah)^4\sum_z f(az) B_z(U^{(k)}),\qquad h=3^k,\quad ah\to0 .
$$
Here each invariant $B_z$ reads a fixed number of
straight products at that resolution and $f$ is the
given continuous compact profile. A fixed microscopic
side is allowed. Take a derivative of this observable
with its smooth group coefficients and with the same
motion of every copy of an edge. The site profile and
terminal weights are not differentiated.

In the notation of [Shift (3)](../overlap_adjoint_20261205/overlap_marked_shift_dec29.md)
put $s=-C^{-1}F^T\xi$ for the entire pre-$D$ stack,
$T_s O=O(\lambda-s)$. For each of these marks the
gluino action is zero. For the gauge action remove the
negative velocity incidence $-I[v_e(s)T_sO\, X_eB]$
and keep $I[v_e(\lambda)T_sO\, X_eB]$ at fixed draws.
This uses the same convention as the graph mark in
[Weak action (1)](../overlap_e12_weak_graph_derivative_20261229/weak.md).
Here $I[\,\cdot\,]$ is undivided integration over the
fine fermions, distinct from the physical list $I$.
The removed term is the exact equation hit at a
velocity endpoint. It uses the other sites, slots,
stencils and births on that draw.

**Claim.** At fixed data, in the full coefficient
variation, the retained gauge mark of $B$ has bound
$C_{t,d}y^{-2/5}$ also in the presence of every other
argument allowed here.

To check the claim, first fix the assignments of every
gauge stencil. Put **all** their straight products beside
the measured arguments in the response calculation of
[Response (1)](../overlap_e12_weak_graph_derivative_20261229/response.md).
Use only the estimate before the derivative on the test.
The added list has a bounded number of straight runs,
uniformly over the chosen sites and widths. Use the
derivative of one such run at a time and its logarithmic
velocity in the appropriate frame. Here are the geometric
checks for this use of that estimate.

* At fixed elementary assignments these runs are additional
  protected axial products in
  [Cuts §§1–5](../overlap_e12_individual_fermion_rays_20261229/cuts.md).
  Split into common intervals when needed. Neither a
  lower length bound nor a separation of endpoints is used
  by those estimates. A shared traversal reads the common
  product. There are boundedly many further exposed ends
  and additional possible lines for witnesses. For each
  unpaired ray the middle-third test of
  [Witness §4](../overlap_e12_individual_fermion_rays_20261229/witness.md)
  counts one further line per run, independent of the
  length. A cut on the added path has no freely summed
  terminal. It uses the target count in Response §2.
* The marked occurrence is straight, even for a single
  fine link. The interior removal of the other fixed
  nonaxial variables uses the unchanged argument of
  Response §3. There are still only polynomially many
  protected axial lines in $1+y$. A long central part
  of the **marked** occurrence need not be isolated
  from other products. The common-through-interval
  argument in Response §4 already permits their full
  repetitions.
* In the remaining counts, a ball of fine radius $R$
  meets at most $C(1+R)$ steps of a straight run on
  the prescribed bounded lifts. There are boundedly
  many new ends for singleton rotations. Thus the
  estimate for the remaining ordinary end, including
  the short-side distance sum of Response §4, has its
  same constant uniformly in the assignments. The
  argument for the sixteen local columns is unchanged.
  These counts charge the fixed number of runs and
  exposed ends, not the number of possible assignments.

This proves the response estimate at a marked straight
product with all other products unchanged. The derivative
of $B_z$ in any one of its group arguments is uniformly
bounded by the fixed stencil norm. Its contraction
against this response therefore costs $C_{t,d}y^{-2/5}$
after summing its bounded list of occurrences. Finally
sum the gauge assignments by the absolute weights
$(ah)^4\sum_z|f(az)|\le C$. This proves the claim.
No weak derivative of a discontinuous shrinking
stencil has been used.

If instead $B$ is passive and the original graph is
marked, use Weak action (3) with those shrinking
stencils included. For several smooth shrinking marks
sum the first variations on the indicated positions.
On a fixed graph the single weak derivative acts on
the joint coefficient. Smooth fixed factors can be
distinguished separately by taking their own ordinary
derivatives with all other positions passive. For a
joint Borel factor there is no such rule on two frozen
copies, by [Endpoints §4](../overlap_e12_weak_graph_derivative_20261229/endpoints.md).

## 2. Elementary positions

At the other positions use the full prescription of
[Action §§1–4](../overlap_e12_individual_fermion_rays_20261229/action.md)
and [Replacement §§1–3](../overlap_e12_conditional_actions_20261229/replacement.md).
Denote by $A_\alpha(M)$ the elementary action marking
a set $M\subseteq K$ of positions. Keep the actual
physical complement, scalar corrections, gauge averages
and joint graph coefficient. In field order use exactly
$$
 \begin{aligned}
  D_H H_p(u)&=E(u f B_p),\\
  D_Y Y(u b)&=\sum_p H_p(u f B_p C^{-1}b^T)
 \end{aligned}                                                     \tag{1}
$$
with $B_p=\gamma_\rho\gamma_\sigma P_+$ on the
unreflected output for $p=\rho\sigma$, $\rho<\sigma$,
and the given reflected version. Only the six-run
clover and ordinary respectively have the displayed
nonzero substitutions. Extend by the odd Leibniz rule
and write $D_{H,M},D_{Y,M}$ for restrictions by position.
Here $u,b$ specify the discrete spatial data and spin row.
On a list $U$ let $[U;I]_N$ denote the actual **unvaried**
coefficient with its physical and gauge positions still
present. Thus a newly inserted equation shares the
one square with every earlier equation.

Write $d_N=g\sqrt a Z_N/(h_Nt_N)$ and let $\kappa$ here
be the one-component clover variance, distinct from the
collar slope. At an elementary equation use the connected
difference of Shift (4), then Shift (5)–(6), including
the plus term in its removed part. Use Shift (3) at an
ordinary factor, the exact local-ordinary numbers and
deletions of [Local tangents (2)](../overlap_adjoint_20261205/overlap_local_tangents_dec29.md)
and the additional $d_N(G_{\rm int}-2\kappa/q_N)D_H$
on the gauge mark as in
[Compensation (5)](../overlap_adjoint_20261205/overlap_equation_compensation_dec29.md).
Here $G_{\rm int}$ is its indicated integral. In the
change from a raw mark on a shared equation square
keep each earlier incident coefficient **once**. For a
partial set it is the difference at full and unmarked
sources, as in Shift (4), rather than a sum of the same
square hits. The retained operations are additive
after that reduction.

With this convention Replacement gives, as measures,
$$
 \begin{aligned}
  A_G(M)&=-2d_N\kappa[D_{H,M}U;I]_N/q_N+O_{t,d,I}(y^{-1/60}),\\
  A_L(M)&=-2d_N[D_{Y,M}U;I]_N+O_{t,d,I}(y^{-1/60}).               \tag{2}
 \end{aligned}
$$
The errors allow application of the fixed physical
operations at the common retained start, including the
scalar changes on each sublist. In particular by
Replacement (2), or by adding the two coefficients
of each mixed hit in Action §4,
$$
             [(\kappa D_H+D_Y)U;I]_N=O_{t,d,I}(y^{-1/60}).          \tag{3}
$$
Indeed each active mixed hit occurs twice with opposite
sign on the comparison product. The passive lists, actual
birth choices, link arguments and output agree in both
uses. No assertion of (3) is made for arbitrary partial
marks.

Collect all marks on the graph, shrinking gauge positions
and $K$ as $A_\alpha^{\rm obs}$. Put
$$
 \begin{aligned}
 A_\alpha^{0,\rm obs}&=E_\alpha^0+W_\alpha^0,\\
 C_\alpha^{\rm obs}&=A_\alpha^{\rm obs}-A_\alpha^{0,\rm obs}.
 \end{aligned}                                                     \tag{4}
$$
As a finite prescription, (4) is the sum of the indicated
incident changes, including the signs of the removed
velocity terms in §1. For example a removal of
$-I[v_e(s)T_sO X_eB]$ adds the corresponding **positive**
term in $C_G^{\rm obs}$. A term involving $\dot t^TKr$
in Shift (5) concerns the two equation ends, even when
the tangent is on a path interior. We keep the lifted
incidences of Shift §4. We have not identified a path
interior with its terminal.

## 3. One elementary contact allowed on the pure equations

Define
$$
  K_G=-\frac{2d_N\kappa}{q_N}[D_H U;I]_N,\qquad
  K_L=-q_N K_G .                                                    \tag{5}
$$
These are prescribed **before** a test is integrated.
The first uses the same local replacement of a marked
clover by a corrected equation as Compensation. It
has the actual root incidence, with $f$ evaluated
at the clover site and its transporter and lifted
spin test kept. It does not depend on the number of
remaining arguments or on the physical measurement.
The second uses the opposite multiple in the other
pure insertion. The freedom in assigning an incidence
between them, including the six breaking changes,
is discussed in Compensation §3. Here we specify
the entire substituted equation, all its output
terms included. We do not need to remove its unmatched
assignments.

By (2)–(3), §1 and Weak action (3),
$$
        \|A_\alpha^{\rm obs}-K_\alpha\|_{\rm TV}
                          \le C_{t,d,I}y^{-1/60},
                     \qquad \alpha=L,G.                            \tag{6}
$$
This uses the unmeasured physical polynomial as an
actual retained insertion throughout the subtraction.
The second line of (2) and (3) are essential for the
$L$ estimate. There is no assertion that the microscopic
gluino shift hits a clover. Equation (5) is an incident
change to the **insertion products** in the next step.
The action on each observed position remains §2, with
its specified spin, sign and velocity.
