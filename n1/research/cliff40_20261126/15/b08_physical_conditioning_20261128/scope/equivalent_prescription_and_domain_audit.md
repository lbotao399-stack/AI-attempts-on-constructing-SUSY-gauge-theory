# Equivalent-prescription options and the actual B08 conditioning domain

28 November 2026 UTC. Human operator: Li Botao.
Author of this scope audit: ChatGPT, GPT-6 Astra Pro, `/root/scope_review`.
Issue 149, task `cliff40-15`, PR 166. Exact input:
`f368a97fba6afa57ba472e898fe71144a4a1aa5d`.

This is an acceptance and algebraic scope audit, with zero new primary
checks and no completion claim. I read the current submitted ledger and
matched its local Git blob to the live input:
`d120aa77ad3db568068919a01a105fb73ab08e3b`.
The full-source Gram option does not presently supply a proved equivalent
mass prescription. The more direct route is the original two Ward residual
equations with the existing mixing coefficient as a search coordinate.
That route still needs an actual positive Wronskian margin and sufficient
complete responses on an independently specified search domain.

## 1. The equivalent-prescription option is explicit and conditional

The unchanged [ledger](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/milestones/ledger.json)
contains the following clause in B08.2:

> A proved equivalent physical prescription may use its own necessary well-posedness statement; this part does not require a physical spectral gap, an arbitrarily larger parameter strip or a particular proof method.

B08.2.1 expressly allows the alternative to use its own sufficient
finite-domain regularity statement, without requiring a complex mass disk
or a polynomial-root construction. B08.2.2 preserves that option.
The accepted [map 1.3.0 refinement, section 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/milestones/B08_refinement_1_3.md)
likewise says that a genuinely equivalent prescription uses its appropriate
quantitative scale and need not introduce a Wilson determinant artificially.

The condition is a proof of physical equivalence. B08.1 still retains the
original PR75 condition, its complete source functional, the macroscopic
separation, both independent integrations in every product, and the
physical limit \(N\mathfrak m_N\to0\). A different source functional
or a different normalization condition cannot simply inherit the already
accepted original-prescription credit. The ban on the earlier fixed-terminal
RC-prime substitution remains; it does not negate the expressly retained
option for a genuinely proved equivalent prescription.

The equivalence supplier must state its domain and the result preserved:
an exact equality of the original mass, equality of the critical set, or
a controlled comparison sufficient for the unchanged physical mass limit.
These are different assertions. Equality of exact zero sets alone does
not establish every proposed rate statement for approximate residuals.
No complete C14/C15 theorem is added as a universal premise; a particular
alternative must prove the particular full-source comparison it needs.

## 2. What accepted B08.2.1 actually supplies

The exact [running-domain theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/domain/original_ward_running_domains.md)
and its [distinct review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/reviews/running_domain_review.md)
retain

\[
3\mid N,\qquad t=N/3,\qquad |m|\le1/2592,
\qquad g_N^2=K_0/\log N.
\]

One fixed positive \(K_0\) is chosen outside a declared countable
exceptional union, and then used at every sufficiently large admitted
period. The original supplier's finite threshold comes from its pinned
ordered weak-coupling input. It does not choose a different coupling
threshold independently at each period, and it does not certify an
arbitrarily preassigned numerical \(K_0\) by that argument alone.
The later accepted all-coupling absolute-calibration theorem removes that
exceptional-coupling obstruction at its stated \(N\ge36\),
\(\beta\ge4\) scope; this strengthens nonvacuity without locating
a critical domain.

For every independently specified real interval
\([m_-,m_+]\subset[-1/2592,1/2592]\) with positive length, the
accepted B08.2.1 supplier gives:

| Quantity | Exact bound |
|---|---|
| Length of a contained closed regular interval | \((m_+-m_-)/[2(12N^4-2N/3)]\) |
| Relative mass response of the original normalized determinant on that interval | \(4(12N^4-2N/3-1)(12N^4-2N/3)/(m_+-m_-)+12N^4/(1-1/2592)\) |
| Radius of a zero-free complex mass disk with center in the supplied interval | \((m_+-m_-)/[4(18N^4-2N/3)]\) |

In the last row, “the supplied interval” means the initial
\([m_-,m_+]\). The real regular interval is selected from roots of
\(\widehat\delta\); the complex-disk center is separately selected
from roots of \(Z_N\widehat\delta\). The proof does not assert
that these two largest-gap constructions select the same center.

For the entire signed cap, the three expressions are respectively

\[
\frac1{2592(12N^4-2N/3)},
\]

\[
5184(12N^4-2N/3-1)(12N^4-2N/3)
+\frac{31104N^4}{2591},
\]

\[
\frac1{5184(18N^4-2N/3)}.
\]

Every finite source degree and prescribed contact is analytic on the
complex disk. This is a finite-domain statement, not an absolute physical
source estimate or an output locality norm. The relative derivative bound
contains an actual denominator value only through its logarithm and does
not calculate an absolute determinant scale.

**No actual critical search interval is specified by B08.2.1.** Its
regular intervals can depend on the interacting denominator and are
explicitly not asserted to contain a critical mass. A new conditioning
proof must identify the domain used by its own physical search and relate
it to the same original prescription and coupling family. Treating one
of these denominator-selected intervals as that domain without another
argument is precisely the insufficiency retained in B08.2.2.2.

No fixed power-law loss is mandatory. The new proof must instead give
actual cutoff-dependent bounds and show how those bounds suffice for the
chosen search and the original physical normalization. Merely naming an
unknown positive minimum does not supply such a bound.

## 3. What a different complete response Gram would need to prove

The [original condition, section 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_critical_control/signal/sources/original_condition.md)
already states invariance under an invertible change of the two readouts,
a common nonzero rescaling of the probe, and movement of the seam.
An invertible readout change multiplies both original determinant
numerators by the determinant of that change. It preserves their ratio,
but does not remove a zero of the original denominator. A normalization
chosen by division by that denominator simply returns to the same missing
conditioning question when its response is calculated.

A genuinely different set of full-source tests is a different problem.
It would suffice to prove that its two readouts are related to the original
readouts by a controlled invertible transformation on all three relevant
original columns, namely the differentiated supercurrent, differentiated
mixing current, and mass current. Without such an identity, or a controlled
physical-limit comparison, positivity of its own response Gram gives no
equality of mass prescriptions.

This can also be seen directly from residuals. Insert any proposed
alternative mass and mixing coefficient into the two original Ward
equations. Their remaining two original residuals, contracted antisymmetrically
with \((\tau_1,\tau_2)\), equal the difference of the two mass
values times \(\delta\). Thus a new test condition that does not
control those particular residuals gives no mass comparison. Dividing
by \(\delta\) at this step without a new supplier would be circular.
An exact full operator Ward decomposition, or sufficiently controlled
irrelevant terms in that decomposition, could provide the comparison;
neither has been supplied by the positive source Gram alone.

The newly accepted [electric/magnetic independence corollary](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_local_current_control_20261128/physical_current/conditioning_attempt.md)
is an actual finite-parameter physical theorem. It proves strictness of
the complete thermal Gram of the electric and magnetic columns. It does
not prove a lower bound for the differentiated mixed response pair or
the transfer-energy spread of their sum. Its explicit positive-matrix
and complete canonical examples already delimit those inferences.
In particular it cannot be substituted for the original Ward determinant.

There is therefore no presently proved Gram-based equivalent prescription
that closes this leaf. This conclusion does not rule out a future genuine
equivalence theorem; it identifies the exact missing comparison.

## 4. The original residual system is a more direct option

The coordinating and physical-current agents are developing the following
certificate from the existing original Ward identities. Its description
here is scope advice and an exact algebraic audit, not independent credit
for their proposed theorem. Keep the existing real mixing coefficient
\(A\) as a trial search coordinate and use the two original residuals
\(s_1+A\tau_1\) and \(s_2+A\tau_2\). No new source is introduced.

The unchanged identities

\[
s_1=\partial_0^c c_2-2\tau_1,\qquad
s_2=\partial_0^c c_1-2\tau_2
\]

give, by direct multiplication,

\[
\begin{aligned}
(2-A)(c_1\tau_2-c_2\tau_1)
={}&c_1\partial_0^c c_1-c_2\partial_0^c c_2\\
&-\{c_1(s_2+A\tau_2)-c_2(s_1+A\tau_1)\}.
\end{aligned}
\]

Suppose the complete-current Wronskian on the right is strictly positive.
At an exact zero of both residuals this identity forces \(A\ne2\)
and \(\delta\ne0\). The unchanged original Ward mass is then zero.
Conversely, every original Ward-mass zero in that domain has both
residuals zero at its original finite mixing coefficient. This is an
exact equality of critical sets on that domain when all finite real
\(A\) are allowed.

For a quantitative example, if

\[
\sqrt{|c_1|^2+|c_2|^2}
\sqrt{|s_1+A\tau_1|^2+|s_2+A\tau_2|^2}
\le\frac12(c_1\partial_0^c c_1-c_2\partial_0^c c_2),
\]

then the complete original determinant obeys

\[
|\delta|\ge
\frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}
{2(2+|A|)}.
\]

The unchanged numerator is also exactly

\[
s_2\tau_1-s_1\tau_2
=(s_2+A\tau_2)\tau_1-(s_1+A\tau_1)\tau_2.
\]

Consequently,

\[
N|\mathfrak m|\le
\frac{2N(2+|A|)\sqrt{|\tau_1|^2+|\tau_2|^2}
\sqrt{|s_1+A\tau_1|^2+|s_2+A\tau_2|^2}}
{c_1\partial_0^c c_1-c_2\partial_0^c c_2}.
\]

All quantities are original amplitudes after their complete integrations;
each product keeps its independent histories. This route does not need
an independently assumed electric-response lower bound: the nonzero
determinant follows from the Wronskian and the trial residual itself.
It does need the actual Wronskian lower scale and upper/response control
adequate for both displayed inequalities.

Restricting \(|A|\) to a finite search range yields equivalence only
for original zeros whose mixing belongs to that range. Keeping all finite
\(A\), or a declared exhaustive sequence of finite ranges with explicit
losses, avoids excluding an original critical point by definition. Any
particular bounded range used in a construction must have its relevance
justified by that construction.

At the original mixing coefficient, the residual is exactly
\(-\mathfrak m(c_1,c_2)\). A stronger imposed convergence rate for
the residual is therefore a sufficient search precision only after its
conditioning factors have been controlled; it is not automatically a
new equivalent definition of every sequence satisfying the original
\(N\mathfrak m_N\to0\). The original physical limit must stay
unchanged. Exact roots remain optional, as in the existing acceptance.

## 5. Nonvacuity and the remaining acceptance decision

A domain defined only by “the residual is small and the Wronskian has the
required positive margin” could be empty. A conditional inequality on that
set is useful progress, but does not itself close B08.2.2.2. Likewise,
renaming a denominator-selected candidate interval does not identify the
actual tuning domain.

A sufficient domain argument could instead start with a nonempty mass
search domain fixed independently of the denominator, using the original
cap and one specified allowed simultaneous coupling family. It would
define the complete residual map on that domain and all declared mixing
coordinates, establish the required normalized response bounds there,
and prove a sufficient positive Wronskian margin there. The preceding
certificate would then condition every candidate reaching the stated
residual precision, without assuming that such a candidate already exists.
The full original cap is one possible sufficient coverage target, not a
new mandatory strip. A smaller independently justified physical search
domain remains permissible.

The actual existence of a candidate or sequence meeting that precision
is the separate B08.3 obligation. The compatible trajectory and final
critical-source identification remain in B08.4 and B08.5. This separation
does not excuse an empty or unidentified domain in the conditioning proof;
it distinguishes a nonempty domain of a well-defined search from existence
of successful zeros or residuals inside it.

The recommended route is therefore to keep the original two residual
equations and prove their actual-domain conditioning supplier. Introducing
a different positive source Gram would add an equivalence problem that
the residual formulation avoids. The present audit supplies no missing
actual-model lower bound, no new atomic completion and no score change.
