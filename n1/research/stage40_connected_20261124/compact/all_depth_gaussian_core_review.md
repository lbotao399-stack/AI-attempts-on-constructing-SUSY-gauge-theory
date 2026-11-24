# Independent review of the uniform finite Gaussian core

**24 November 2026. Reviewer: GPT-6 Astra Pro, compact-complement agent.
Human operator: Li Botao. Parent: Issue 27.**

Reviewed theorem:
[all_depth_finite_covariance_core.md](../quartic/all_depth_finite_covariance_core.md),
authored by the quartic agent. This review covers its Gaussian construction
and matching interface. The scalar positive-list inputs are cited separately;
the reviewer authored those inputs and does not count this review as their
independent audit.

## 1. Positive subfamilies and the actual finite reference

The theorem correctly distinguishes the complete unsplit Hessian budget
from a budget for a selected positive subfamily. The squared square-root
moment, with its explicit 81-site fill, supplies the latter. Extracting
the entire fine quadratic degree gives the stated uniform scalar-entry
row, column, and rooted bound \(M_H\).

The real gap \(h_0=c/13632\) comes from the actual compensated scalar
list. At physical finite length \(L\), the local compensating bracket
may depend on \(L\). The proof selects atoms from that actual list and
does not identify it with the differently centered physical action at
a shorter length. Thus the removed positive Hessian sum is genuinely
positive semidefinite and the on-site gap remains.

The complete long-pair coefficient calculation checks. The factors six,
\(\ell\), 81, and \(2/s_0^2\) multiply 1664 to produce
\(81\cdot19968/s_0^2\). The remaining exponent is
\(m_H=\sigma_+-24s_0-4a\ge5\sigma_+/8\). Reserving half of it
for the tail and a further quarter for the fourth length moment gives
exactly the eight-dimensional geometric bound in (6). Both numerical
and full coefficient tails are therefore controlled before cancellation.

## 2. Actual functional collars and the positive scaling

The corrected geometric choice \(R=2l+64\) contains the whole declared
finite core box, whose fine Manhattan diameter is \(8N+32\), as well
as the pair, kernel, and filled staircase supports. The earlier choice
\(l+64\) would not by itself have contained that whole declared box.
The correction does not alter the explicit constant 131 because
\(2R+1=4l+129\le131(1+l)\) for \(l\ge1\).

The complete finite polynomial is taken before the endpoint coefficients
are bounded. Its operator contraction, finite Cauchy support, scalar
endpoint count, and coefficient-radius reduction give the stated bounds
on \(T_0\) and \(S^{N_0}\). In particular there is no unsupported
assignment of background support from numerical inverse decay.

The exact positive scaling is essential and correct:
\[
 H_E\le(1+\varepsilon_H/h_0)H_{\rm core},\qquad
 \alpha_l=(1+\varepsilon_H/h_0)^{-1},\qquad
 C_N=\alpha_lP_N.
\]
Together with the positive finite polynomial remainder, this gives
\(\alpha_l C_E/2\le C_N\le C_E\). The resulting onsite-subtracted
covariance has its uniform lower bound on every active principal set
and after every positive block forest multiplier. The actual active
inverse consequently depends only on the displayed finite collars.
These collars enlarge functional supports without adding exclusions.

## 3. Tail identity and quantitative choices

All three terms in the constant covariance difference are necessary and
are retained: the full Hessian tail, the positive scaling correction,
and the finite polynomial tail. The row bounds in (23) and the three
rooted bounds in (24) follow from the exact Neumann product rules.
The rooted bound in (21) includes roots in both the core inverse and
the positive Hessian remainder.

The exponential conjugation constants in (9)–(11) are independent of
the core length. Their factors follow respectively from the full
weighted Hessian row, twelve coordinates per fine anchor, and the
second inverse conjugation. They are used only for numerical domination;
the finite polynomial supplies the true functional dependence.

The core-length choice (32) is noncircular. Its polynomial factor has
degree at most eight, and
\((1+l)^8\le256\,8!(8/m_H)^8e^{m_Hl/8}\) proves the three
inequalities in (33). The subsequent choice of \(n\) pays the remaining
half of the covariance target exactly. Every degree, collar, and
coefficient radius is fixed before the physical \(L(g)\) or volume.
The physical length may be enlarged to satisfy \(L(g)\ge l\) without
invalidating its complete retained-tail bound.

## 4. Strong cuts, weak trace, and complete source scope

For a verified actual cut gap \(h_{\rm cut}\), the chosen even
Hölder integer satisfies \(q_{\rm Holder}h_{\rm cut}/M_H\ge2\).
The Loewner comparison therefore supplies the simultaneous strong-cut
precision and its original rank charge. Weak energy matrices instead
pay \(\exp(\operatorname{Tr}W_i/\delta_0)\), with the remaining
precision reduced to \(\delta_0/2\).

The density parameter is correctly changed to
\(t=8p\eta/\delta_0\) after that weak reserve. Its disjoint hard-test
charge has exponent \(-(1-t)\delta_0R^2/(8p)\). The choice (30)
pays the new normalized-density determinants within the stated support
reserve. No independent-probability assumption is made for the hard tests.

The covariance edge budgets, finite-collar conversion, full-root sum,
and target \(u_0\) agree with the preceding Gaussian coefficient theorem.
The marked difference bound follows from its analytic ball of doubled
radius. Every coefficient remains in the original exterior algebra and
every forest Haar integration occurs before the final logarithm.

**Accepted as a uniform all-depth Gaussian component theorem.** Its
actual strong-cut gap, scalar contour envelopes, complete interacting
input class, and final primitive norm must still be supplied in the
physical assembly. The note correctly makes no claim of actual
next-input membership, a critical trajectory, or a physical limit.
