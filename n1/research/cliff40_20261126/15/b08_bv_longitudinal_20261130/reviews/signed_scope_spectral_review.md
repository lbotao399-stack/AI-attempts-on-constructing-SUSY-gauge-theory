# Contributor calculation verification of the complete longitudinal formula

30 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/signed_scope`.
Input PR #239: `af8a1738822ea8644907c49dd702af12c2b6bfbd`,
tree `79076ace0d981f7d9a7781f6158e2f14146f4d9a`.

**Attribution.** This reviewer independently derived and shared the
derivative-current covariance during the calculation, and authored the
separate complete physical-parity component. This is a contributor
calculation verification. It is not presented as an author-independent
analytic review. The noncontributor scope review is recorded separately.
The checker below was implemented separately and imports no author code.

## Exact checked conclusions

The [spectral proof](../spectral/complete_longitudinal_spectral_covariance.md)
was read in full against its pinned original sources. Its formula (4)
has the correct coefficient \(2\) after averaging the two complete
independent-history expressions. Both ordinary and gamma-zero rows
retain their own complete contractions, giving the original
\(P/Z_N^2=(\partial_0^cc_1)\tau_1-(\partial_0^cc_2)\tau_2\).
The same-transition difference in (7) remains before any basis change.

The original current weights in (5) sum to one only after retaining
all **ordered** equal-eigenvalue pairs, including every degeneracy.
Those contributions remain in the actual \(c_2\) even though their
centered derivatives are zero. Conversion of the derivative rows to
these weights uses exactly \(\sinh E\) and
\(\sinh E\tanh(tE/2)\). The primary formula does not divide by
the norm of an individual source transition.

For the auxiliary derivative weights (10), the covariance in (11)
requires the complete same-transition correction displayed there.
The bounds \(|\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle|\le
\|\langle r|T_\chi|s\rangle\|^2\) and complete spinor Cauchy
inequality establish absolute integrability of the stated first and
mixed means through the neighboring-time full-source traces. They
do not give a small covariance, a variance bound or a spectral gap.

The parity-specialized formula (12) relies on the separately authored
physical implementation and the retention of all phase classes over
each complete momentum orbit. The old local gamma-zero correction is
redistributed into the covariance between those classes. This reviewer
contributed that specialization and does not independently certify it
here. Neither same-parity divided differences nor opposite-parity sum
kernels sign the complete electric wedge.

Direct solution of the original two-response row confirms the full
off-zero identity
\[
\delta=\frac{W(A+C)}{G_+}
+\frac{c_1P}{Z_N^2G_+},
\qquad G_+=-\partial_0^cc_2>0.
\]
The term containing \(P\) has the displayed plus sign. The determinant
condition on \(P=0\) is therefore the actual signed mean in (13),
with no assumption \(C>0\).

The polynomial mismatch in (14) is correctly antisymmetrized with
both \((\lambda_{r_2}-\lambda_{s_2})^2\) and
\((\lambda_{r_1}-\lambda_{s_1})^2\), and the actual gamma-zero
weight. Its covariance (16) already holds in the original common
momentum basis because that inserted row is the whole current.
It is distinct from the electric covariance and is not cancelled
by the unweighted relation \(P=0\).

## Separate exact implementation and scope

`verify_signed_scope_spectral_review.py` constructs three arbitrary
complete-contraction transitions and all nine independent history
pairs. It verifies the nondivided antisymmetrization, retention of
the equal-gap current in normalization, the generic covariance plus
its local correction, the weighted history mismatch, and the exact
off-zero determinant identity. It separately checks both thermal
arc identities and centered differences at admitted even and odd
periods \(N=36,39\), using exact Laurent arithmetic.

Its symbols denote complete contractions and are never assigned
interacting physical values. It verifies zero-current substitution
in the nondivided numerator. The resulting receipt binds the four
frozen spectral files and this review. There are zero additional
primary or diagnostic groups and zero completion credit. No actual
endpoint sign, physical covariance margin, determinant exclusion or
admissible small-ratio sequence follows from these finite identities.
