# Absolute calibration for the additional smooth prescription

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 and C16.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 7a86c1a741db3f520b0188c5baca552b234e377e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7a86c1a741db3f520b0188c5baca552b234e377e).

## 1. The same physical test on the two families

Declare (1) of [Weight](weight.md) with one of the fixed
sign sequences of its §3, and $\rho_0=r$ chosen there.
Use the original AP spin prescription of
[Spin §5](../../../milestones/overlap_spin_1_12.md),
including the normalized values on the separate calibration
family and both distances on the fitted family.
Use the real lift, two traces, all four central differences
and the complete defect including its cubic term in
[AP (1)–(4)](../overlap_antiperiodic_ward_dec25.md).
The quotient is defined only for nonzero vacuum and
nonzero determinant. The zero-soft-mass condition is
$\mathfrak m/a\to0$ at fixed period. All weights on a
single finite grid are constant under the bare parameter
derivatives. Thus [Response](../ward_mass_response.md)
applies to the finite linear combination exactly. The
undivided integrals retain the whole source polynomial
and its contacts, with all zero-mode saturation terms.
For a parameter derivative of normalized readings,
differentiate the numerator and vacuum separately.
For example where the physical quotient exists,
$$
  \partial_m\mathfrak m
       =\frac{\partial_m\widehat P}{\widehat\delta}
          -\frac{\widehat P\,\partial_m\widehat\delta}
                 {\widehat\delta^2}.
$$
The hats of [Fitted §2](../overlap_fitted_calibration_dec25.md)
remove the common energy constant before integration.
Each determinant uses **products of independently integrated**
entries. Apply the product rule to both factors. On the
kinetic refit add the derivative through the bare gauge
coefficient of [Fit (2)](fit.md), with the corresponding
energy mark, the derivatives of any varying rows, contact
and blocking compensators, and the explicit coupling
derivative of the defect when used. The analytic domains
are specified in §§1–2 and in [Tube](tube.md). These choices
specify the additional B08.1 realization.

First take the auxiliary family of
[Calibration §§1–4](../overlap_antiperiodic_calibration_dec25.md)
at spacing $a=\ell/N$ and $\beta_N=4\log N/K_0$.
For each even $N\ge16/r$ list **all** normalized
restrictions of Weight (1) on $x/N$. There is a strictly
interior point by the nearest axial site, and the signs
which matter are a computable finite set. The list may
include duplicates. For each item use the two nonzero
free residue tests for admission in Spin §5 by the
real algebraic decision of
[Criterion §3](../overlap_spin_criterion_dec25.md).
All entries are admitted beyond the common onset by AP (9).
Before that onset retain every admitted item, even at
an $N$ at which another item fails. If none is admitted
there is no condition at this $N$.

In stage $j$ of the interval procedure use every admitted
item at that $N$ together. The union of zeros of the two
nonidentically zero entire functions for all these items
cannot fill a real interval. The vacuum is positive.
Dovetail all rational points in the preceding open
interval and all enclosure precisions. At the first
success take $\eta_N$ as in Calibration §3 from the
**minimum** certified distance of all the required
values from zero. The bound $N^5/1200$ on the three
derivatives in $K$ is unchanged by taking normalized
nonnegative combinations. The same closed interval
with radius at most $\eta_N\,1200/(2N^5)$ works for
every item. Nested diameters tend effectively to zero
by also imposing the bound $2^{-j-2}$ on the radius.
This gives one computable $K_0$ and the dyadic scales
independently of the good sign sequence. The normalized
determinant margin is $\eta_N^2$ at zero and the complex
bounds on the common mass disk are Calibration (4)
with the same $M_N$. At every admitted cutoff of the
declared weight the exact zero is still $m=0$ by AP (4).
The separate family uses this root only. There is no
claim that its small disk reaches $a\rho$.

## 2. The physical target interval at the exact massless reference

Here use the enumeration of [Fitted §3](../overlap_fitted_calibration_dec25.md)
with index $r'$ for period, depth and distance, and the same
bounds $A,w$ on the coupling range and target interval
there. Increase the minimum side as in its §1. Every item
of the finite list of normalized restrictions on the given
mesh satisfies AP (9), at both distances. This time test
**all four** functions of Fitted (2), including the mass
derivative of the undivided numerator. The bound
$4(1+E)M$ of its (3) is uniform on the list, where $E$
is the plaquette energy bound and $M$ the finite
coefficient bound of Fitted §2. The free residue is used
only for nonidentity. It gives no quantitative margin
at the physical coupling.

At a fixed entry mark a closed cell if it fails any test
for any restriction at the indicated rational precision.
At this entry there are just finitely many entire functions,
each nonidentically zero. The enlarged sublevel sets
in Fitted §3 still have measure tending to zero by a
finite union. Hence one search terminates with total
marked length at most
$$
                  (398/399)\,w\,2^{-r'-j}
$$
for each positive integer $j$. The inverse-image loss
in the physical target coordinate is at most $399/398$
by [Trajectory (6)](../overlap_occupied_trajectory_dec24.md).
For each $j$ the sum of excluded lengths is at most
$w2^{-j}$. The union of the good sets over $j$ has
full measure since the intersection of their complements
has measure at most $w2^{-j}$ for every $j$.
With this choice of $\eta_{r',j}$, Fitted (4)–(7) hold
at the massless reference on **both** distances for
all restrictions, including the eventual declared one.
The computable list and searches do not evaluate the
selected target or its inverse RG map. This is the
simultaneous full-measure set used in Weight §3.

For the unscaled test, restoring
$a^4\sum_{x\ \mathrm{on\ the\ mesh}} f(ax)$ multiplies the
two determinant polynomials by its square. This number
is positive and uniformly bounded above and below on
each fixed-period tail by convergence of Riemann sums
to the positive integral. The quotient is unchanged.
No estimate in the next section requires dividing
by the smallest computed dyadic bound at a growing
cutoff.

## 3. Which condition is used on each trajectory

For the zero-mass reference the calibrated solution,
its two kinetic data and its normalized finite-source
identities are as above. For the fixed-bare-coupling
comparison of #1611 and, separately, for [Fit (1)](fit.md)
use [Tube (3)–(4)](tube.md). These give the independent
absolute scale needed on the larger domain, including
the complete response and the physical residual at
every retained positive mass. In particular no inference
of the form $a\rho\le\eta_{r',j}^2/(8M)$ is needed.
The physical sequence at each included period begins
only after its stated onsets. For the additional histories
one has, with the notation of [Ward](ward.md),
$$
 \left|\frac{\mathfrak m}{a}\right|\le E_N\,m/a,
 \qquad
 \frac{|U|}{2}\le|\mu_0/a_0^1|\le\frac{3|U|}{2}.
$$
The second comparison is [Ball (5)](../overlap_charged_ball_dec25.md)
or [Refit (4)](../overlap_charged_refit_dec25.md) respectively.
Thus $U=0$ is the unique local-logarithm zero there.
By Fit (3)–(5), $|U|$ is between fixed positive multiples
of $(1+n)m/a$ on either real sequence. Both physical
conditions hold on $0\le m/a\le\rho$. In fact the Ward
residual is at most $C E_N|\mu_0/a_0^1|/(1+n)$ there.
No uniform inverse of the Ward quotient follows on a
fixed neighborhood.

These are applications of the controlled-residual
provisions of [B08.3 part 1 and B08.4 part 1](../../../milestones/B08_refinement_1_1.md).
The simultaneous output-coupling clause of B08.3 part 3
has exact kinetic data on the refit. At fixed bare
coupling the kinetic equalities at zero remain the
reference conditions, with the limiting interpretation
of [Ward §2](../../mass_gap_d01_vanishing_sea_mass_20261229/ward.md).
Changing the weight touches no kernel, source,
chirality calculation or positivity estimate of B09
or B08.5. On the massless reference the Ward zeros
in [Common §2](../overlap_antiperiodic_common_dec25.md)
hold by AP (4) and §2 above, so the rest of that proof
is unchanged. On a positive sequence the additional
locality, source, chiral and supersymmetry estimates
must still hold on that **same** law. No implication
from a determinant margin to any such estimate is used.
