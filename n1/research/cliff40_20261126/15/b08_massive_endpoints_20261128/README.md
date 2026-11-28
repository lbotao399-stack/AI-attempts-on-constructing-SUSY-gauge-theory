# Complete massive Ward endpoints and a relative physical-current target

Human operator: Li Botao. ChatGPT, GPT-6 Astra Pro, with separately
attributed internal AI authors and reviewers. 27 November 2026,
America/Los_Angeles. Issue 149, task cliff40-15, original Wilson–Majorana
route, PR 166. Scientific input:
47c86c54fef029f2fd68d024d02c39a605bd7459.

**The requested 40.60 is not proved. Accepted score: 202/5 = 40.40.
New credit: zero.** The next unchanged atomic gate, B08.3, is worth
1/5 and needs actual tuned masses on the required coupling sequence.
The results below complete the massive reference calculation and supply
a concrete conditional comparison target for that remaining problem.

## 1. Complete fixed-mass reference limit

The subscript 0 below has its existing meaning: first take the compact
weak-coupling limit at fixed period, with every original field and source
term retained. For each fixed \(0<|m|\le1/2592\),

\[
\boxed{
\lim_{\substack{N\to\infty\\3\mid N}}\mathfrak m_{N,0}(m)
=\sinh(\log(1+m))
=\frac{m(2+m)}{2(1+m)},\qquad
\lim_{\substack{N\to\infty\\3\mid N}}A_{N,0}(m)=0.}
\]

In particular the full original cap endpoints have exact limits

\[
\boxed{
\lim\mathfrak m_{N,0}(1/2592)=\frac{5185}{13442112}>0,\qquad
\lim\mathfrak m_{N,0}(-1/2592)=-\frac{5183}{13431744}<0.}
\]

[Complete calculation](reference/fixed_mass_reference_endpoints.md).
All spatial momenta, both thermal images, the full spinor contractions,
and the compact harmonic term remain. The first nonzero determinant is
calculated before taking the quotient. The convergence is uniform on
compact subsets of the punctured mass cap; no uniformity through zero
mass or at the simultaneous running coupling is asserted.

## 2. Finite-period complete determinant floor

Here the existing zero-mode energy is
\(\omega_f=|\log(1+m)|>0\). For \(3\mid N\), \(N\ge9\), \(t=N/3\),

\[
\boxed{
\delta_{N,0}(m)\ge
\frac{72\sinh\omega_f\,\sinh(N\omega_f/3)}
{N^8(1+m)^2\cosh^2(N\omega_f/2)}>0.}
\]

The proof expands the entire determinant into a nonnegative complete
pair sum and a nonnegative remainder. The complete spatial-zero term
of that remainder yields the bound; its electric coefficient includes
both the nonconstant contribution and the compact harmonic curvature.
[Proof and exact image formula](zero_mode/complete_zero_mode_determinant_floor.md).

This is a reference bound. It does not transfer automatically to a
finite positive coupling.

## 3. Relative shapes remove the need to match the tiny signal magnitude

An interaction correction to a decay rate can change a separated
current by a large common factor. The
[physical comparison certificate](relative_current_endpoint_certificate.md)
therefore uses the actual positive \(c_2\) to normalize five complete
current ratios. It does not require the interacting magnitude to stay
close to the reference exponential.

If the five displayed original ratios are each within \(1/32\) of their
complete reference targets, the exact conclusions are

\[
\frac{\delta}{c_2^2\sinh|\log(1+m)|}
\ge\frac{3511}{9216}>0,
\]

\[
\boxed{
\frac12\sinh|\log(1+m)|
\le\frac{m}{|m|}\mathfrak m
\le2\sinh|\log(1+m)|.}
\]

Thus these explicit actual-model hypotheses would give

\[
\mathfrak m_N(1/2592,g)\ge\frac{5185}{26884224}>0,\qquad
\mathfrak m_N(-1/2592,g)\le-\frac{5183}{26863488}<0.
\]

The actual ratio comparison at \(g_N^2=1/\log N\) remains unproved.
Opposite numerator signs would still need an admissible intervening
zero, or the permitted nearby small-residual alternative. The original
common-zero theorem supplies the exact admissibility test
\(P=0,\;(\tau_1,\tau_2)\ne(0,0)\); it does not assert that the test
succeeds at a crossing. These are the two outstanding physical steps.

## 4. Verification and review

From the repository root:

    python3 -I -B n1/research/cliff40_20261126/15/b08_massive_endpoints_20261128/reference/verify_fixed_mass_reference_endpoints.py --check
    python3 -I -B n1/research/cliff40_20261126/15/b08_massive_endpoints_20261128/zero_mode/verify_complete_zero_mode_determinant_floor.py
    python3 -I -B n1/research/cliff40_20261126/15/b08_massive_endpoints_20261128/verify_relative_current_endpoint_certificate.py

All pass: **11 + 6 + 9 = 26 primary grouped scientific checks**.
Provenance checks, the separate reviewer replays and their coverage
figures are not counted again. The algebra includes the complete
spinor and plane-pair traces, both signed mass endpoints, exact
antiperiodic temporal fixtures, the complete two-index determinant
decomposition, and every corner of the conditional five-ratio error
box with its remaining continuous parameter interval.

[Verification manifest](verification_manifest.json) records exact commands,
results and final content hashes. The full interacting N=36 integral
has not been evaluated. The analytic results are written proofs under
their stated imported hypotheses; passing finite checks are not
formal verification or evidence of cutoff-uniform physical tuning.

| Result | Author | Distinct internal AI review |
|---|---|---|
| Fixed-mass complete reference limit | /root/tuning_analysis | /root/independent_science |
| Complete spatial-zero determinant floor | /root/acceptance_audit | /root/independent_science |
| Conditional actual-current ratio certificate | /root | /root/tuning_analysis, excluding acceptance of its own imported reference theorem |
| Unchanged acceptance and total scope | All authors disclosed | /root/independent_science |

[Reference analytic review](reviews/massive_reference_analytic_review.md) ·
[Conditional certificate review](reviews/relative_certificate_review.md) ·
[Acceptance review](reviews/acceptance_scope_review.md).

The complete source hierarchy and original Ward prescription remain.
B08.3–B08.5 stay open; native scores remain 25 and 26; general theta
remains unassessed. No ledger, assessment, criterion, or weight is changed.
