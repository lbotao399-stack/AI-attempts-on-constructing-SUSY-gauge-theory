# One physical prescription and the two limits

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

We finish [Start](start.md). All limits and new lower
bounds here are subject to the same hypotheses as there.
We make explicit what the reference fit fixes, and which
estimates are on the new law itself.

## 1. Physical definitions

Use exactly the joint list of
[Fixed limit §1](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md).
Keep the increasing reference calculation, wave factors,
field identifications, physical units, multiple-label Taylor
terms and scalar subtractions. The physical operators are made
at **one** delayed start $t$ on every sublist of this
prescription. This includes the physical list alone. Keep
the microscopic scalar correction of
[Sewing §4](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md)
from the reference calculation at zero mass, unchanged as
a choice of renormalization constants. It is computed
without filters, as are the fitted numbers in the operators.
The constants are common to the two calculations. It is
important that this is a prescription for all observables
before taking expectations. No massless conditional density
or vacuum divisor is used on the positive-mass side.

More explicitly, at thickness $N$ and a fixed selected
period $d$ the reference arrays are deterministic data.
The dynamical law is the gauge density and the complete
Berezin integral with $D_m$ in [Source (1)](source.md),
including the correction and contact rules of
[Paths §2](paths.md). The physical scalar operator
$e^{D(f)}$ of Sewing §4 is one fixed triangular change on
the source list. Its coefficients are bounded uniformly at
fixed period on the enlarged test boxes by
[Translations §3](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
It occurs on the two sides of the uncut comparison and
on both sides of the spectral comparison. The operators
on the rest of the list are the same functions of the
bare links and the common auxiliary history, before
performing the two different Berezin integrals. In
particular the pullback $B$ in the raw arguments is
unchanged. Use the left sources with the signs of
[Physical §3](../overlap_adjoint_20261205/overlap_window_physical_dec28.md).

This fixes a scheme. It does not assert that a fresh
finite-cutoff fit at nonzero mass would produce the
identical wave, scalar, or third Ward reading. The
convergence statement below proves equality of the
**limiting** calibrated hierarchy. The bare mass and
$m/a$ vanish. Moreover it vanishes in the physical
signed-mass unit on the selected tail, by the polynomial
loss on the terminal plateau in
[Probe §2](../overlap_adjoint_20261205/overlap_window_probe_dec28.md)
or [Mass unit §§1, 5](../overlap_adjoint_20261205/overlap_window_mass_unit_dec29.md).
For the latter conclusion one includes the finite
prefix conversion at each stage before taking $N$
large. No lower bound on a propagator at zero mass
is inferred from this calibration. [Ward (1)](ward.md)
also treats the original local soft-mass quotient at both
specified distances on the cofinal period list.

## 2. The uncut comparison at fixed levels

Let $l$ be the largest fixed observed level and $l<t\le s$.
The letter $s$ here denotes the stop in Start, which may
be much finer than $t$. Write $\omega^m_{l,t,N}$ for any
joint coefficient on the measured graph and the history
from $l$ through zero, with all its observed slots.
For fixed levels and a fixed data class, along the candidates
at this plateau we have
$$
 \|\omega^m_{l,t,N}-\omega^0_{l,t,N}\|_{\rm TV}
                           \le C_{s,t,l,d} y^{-1/60},               \tag{1}
$$
uniformly for $\rho/2\le m/a\le\rho$. Here the two
prescriptions are identical except for use of their own
fermionic laws and the corresponding equation and centering
identities. Constants at $s,t,l,d$ can also depend on the
fixed class and plateau.

We give the details for the measured law, since convergence
of the retained ket on its own would not imply (1).
Use [Analytic (5)](analytic.md) and [Paths §3](paths.md)
at $s$. Replace the elementary coefficient by
$\widehat Z T^{m,\mathrm{ph}}_s$ and transfer through
the lower levels with their unchanged contractions. The
degree scaling on $T^{m,\mathrm{ph}}_s$ may be dropped
at cost $P_N m$, by fixed dimension and the pointwise
polynomial bound on $\widehat Z$.
The further ordered operator at $t$, and all terms
from its expansion onto the output, cost only fixed
constants at these fixed levels by
[Cuts §3](../overlap_adjoint_20261205/overlap_window_contacts_dec28.md).
Apply the same bounded operators on both sides.
For the zero-mass calculation one uses the original
Contacts and Sewing estimates at the fixed start.
The gauge choices read below $s$ can depend on the
level-$s$ links but do not recalculate the finer
selected links in [Links §3](links.md).

Take the ternary grid width $h$ with
$y^{-3}\le ah<3y^{-3}$ from Sewing §1.
It divides the number of microscopic spacings per
retained cell. For the averages of
[Widths](../overlap_adjoint_20261205/overlap_division_widths_dec25.md)
below $h_*$ use [Local (5)](local.md). The mean can
be replaced by the same massless vacuum mean. Between
$h_*$ and $h$, replace the bounded number of grid
edges in each first or second moment by independent
Haar edges after combining repetitions, by Links §3.
Use $\nu_m$ for the centered square bound and $p_m$
for a scalar vacuum mean. Both readings have the
same one-traversal estimate. The difference of the
means from the corresponding Haar mean costs
$C_{s,d,A} y^{-A}$ for every fixed $A$, also on
the massless side. The Haar variance is bounded by
$C(au)^4$ at width $u$ in lattice units, from the
overlap count in Sewing §2. This proves its (3),
up to a fixed constant, with the **same** scalar
means below $h$ on both sides. Telescope the bounded
averages and use the integrated moments of Paths §2.

For the remaining data use the exact graph reduction
of Sewing §3. The measure carrying the physical
operators alone is covariant under site rotations,
and those rotations off the grid act trivially on the
fixed output. This is unchanged since $U_m$ is invariant.
The short subdivisions are therefore treated by the
same vertex averages, including one-bond intervals
and all repeated edges. The ensuing straight traversals
use the second consequence of Links §3, now for the
vector measure. The count of these traversals and
the payment of the polynomial coefficient costs by
the arbitrarily large power in the Haar error are
as in Sewing §§3–4. In particular no extra test of
a chosen integration link is allowed between this
step and the next.

Consequently both readings, up to $C_{s,t,l,d}y^{-1/60}$,
are the same discrete measured factor
$\bar E\, W_*(\widehat Z E\,dH)$ of Sewing (2)
times their respective physical marginals. Its
absolute norm at fixed degree is bounded uniformly
by Sewing §4. For the difference of the physical
marginals use Analytic (5) on the data through $s$
followed by the bounded operations just described.
This costs $P_N\rho$. Include the reference scalar
terms on every complementary sublist and take the
projection to the requested graph. This proves (1)
without an estimate in variation between the two
bare microscopic laws.

## 3. Choosing the levels

Take the common choices of
[Selection §§1–2](../overlap_adjoint_20261205/overlap_full_action_selection_dec26.md)
and [Diagonal §§2–3](../overlap_adjoint_20261205/overlap_window_diagonal_dec28.md).
Use the recurring depth classes and order of construction there.
First use the original subselections and common weight of
[Ward §§3–6](ward.md), keeping the cofinal periods there.
Only finitely many additional lower bounds at each fixed
order enter this proof.

1. At plateau $J$ freeze its initial stretch through $s\ge J$.
   Include the first $J$ periods and integer data classes of
   Diagonal §2. For every $0\le l<t\le J$ require the errors
   in (1) and [Sharp (2), (5)](sharp.md) to be at most $1/J$
   on the finite basis tests there, including all normalized
   observed slots, allowed occurrences, graphs and measured
   budgets. Sum over the finite pattern counts as there. Use
   $H\le J$, $b\ge1/J$ for the high values. Also
   require the last bound of Sharp §2 for its specified
   inner scale with all the fixed-level costs. For the comparison
   take **all** heights at once. Include the bounds on $m/a$
   and the mass conversion of §1 tending to zero. Include
   the two margins and the physical residual bound in Ward
   (1), making each residual at most $1/J$. For the
   estimates before choosing the physical start one uses
   normalized coefficient tests at the lower levels before
   the physical operators and reference scalar, as in
   Diagonal §2. These tests need only the fixed-prefix row
   and transfer bounds. Equation (1) applies to them by its
   proof with the corresponding basis evaluation in place
   of the physical operator. The uniformity in the geometry
   classes is the one in Fixed limit §2, with its separate
   cases of equality and its margins.
2. These requirements hold on all sufficiently late
   candidates at that plateau. Indeed $v\to\infty$ and
   $v=o(u)$ there, $\delta>0$ in Columns (1) is fixed
   and $y\to\infty$. No uniform lower bound on $\theta$
   or $\delta$ as $J$ increases is required. Choose an
   actual candidate on the original selected subsequence
   with the bare equalities of
   [Common §1](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md).
   Extend to the next recurring subresidue with its
   required recoveries and ramp as in Diagonal.
   This fixes one sequence, including (1) of Start on
   every selected depth, independent of any later test.
3. Make the fixed-period subselections for the massless
   reference as in Fixed limit §1, including the countable
   collection of shrinking sequences. At every fixed
   $t,l,d$ the additional errors tend to zero by steps
   1–2. Indeed the number of slots in a prescribed
   operator at fixed $t$ is fixed and its coefficient
   costs and those of the physical scalar are bounded.
   Now take $t_j$ of Fixed limit §2 above the first $j$
   observations and references. At this fixed $t_j$
   increase its cutoff onset $N_j>t_j$ to pay all
   three additional errors to $1/j$ on every remaining
   selected cutoff for these classes. Increase the
   onsets strictly, with the required plateau indices.
   Put $t(N)=t_j$ for $N_j\le N<N_{j+1}$. No step
   depends on a single choice of sharp partitions.

The reference link placements, choices of widths, contacts
and massless limiting densities now satisfy Fixed limit
§§3–5. Equation (1) transfers those limits to the actual
law (Start (1)) at the same delayed start on **every**
sublist, including the physical one. For example only the
massless side uses the estimate from delayed to microscopic
birth in
[Limits (1)](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md).
The positive-mass side is defined directly by its delayed
observables. Neither direction commutes a filtered operator
from that start to $N$.

## 4. Identification of the distributions

The fixed list estimates are in the norms of Diagonal §4.
The extension to smooth joint tests uses the same absolutely
summable tensor expansions with the prescribed finite
derivative costs. The variation bound precedes the action
of bounded jointly Borel weights on the measured graph and
history. The local label and current changes of Physical
§§2–3 are finite on each such list, with the same sublist
prescription and the same limiting contact matrix. Thus
the uncut limit is identical including the opposite-Weyl
reflected readings. Sharp (2) controls the unweighted
comparison on the full spectrum. Sharp (5) identifies
the grouped low and high values, first at fixed $b>0$
as the spacing decreases, then as $b$ decreases to zero.

Finally take the same selected period limit as in
[Volume §§1–4](../overlap_adjoint_20261205/overlap_joint_schedule_volume_dec26.md).
The limiting functionals at each such period already
agree, so its compact-support bounds and distribution
identifications apply directly. This includes its test
completions and its volume subselection. There is no
constant claimed to be uniform over unrestricted
microscopic measurements on a growing torus. This
finishes the assertion on the domain of Start.
