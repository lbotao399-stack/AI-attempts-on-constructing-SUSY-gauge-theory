# Distinct analytic review of the complete Haar-sign certificate theorem

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
28 November 2026, America/Los_Angeles. Author of the reviewed theorem:
`/root/integrated_tuning`. The reviewer did not author the theorem,
its proof or its finite checker. This is an internal AI review, not
external human refereeing or proof-assistant verification.

## Decision

Accept the finite-regulator certificate and completeness theorem at
its stated scope, the exact four-history residual identity, and the
explicit auxiliary full-gauge-variable example. No actual Ward sign,
actual residual witness, cutoff-uniform degree bound, or B08.3
completion is accepted. The score increment is zero.

## Original amplitude and history accounting

The two-history kernel uses full original Berezin polynomials before
gauge integration. Multiplying separately integrated amplitudes
requires independent histories. The written formula gives exactly
the original unnormalized numerator and determinant, with their
original ordering and source traces. It contains no division by a
fieldwise Pfaffian, and hence retains physical kernel strata.

The square of either two-history integral requires two independent
copies of that pair, so four histories in the strict residual
certificate are necessary. At a zero determinant,
`(eta/N)^2 delta_hat^2-P^2` cannot be strictly positive. The strict
inequality therefore certifies both original admissibility and the
stated physical residual. No stronger scheduled decay rate is imposed
on the original asymptotic condition.

When an intermediate Clifford-frame polynomial is complex, taking its
complete real part is justified only with the inherited reality of
its fully integrated original amplitude. That qualification is stated.
The operation does not discard spinor or gauge coordinates. The full
independent-history polynomial must be formed before this operation;
the manuscript's four-history prescription has that order.

## Soundness and completeness

The sign of the drift term in the weighted divergence is correct:
`X(exp(-beta A) XH)=exp(-beta A)(X^2H-beta(XA)XH)`.
Every generator is skew adjoint for normalized Haar measure, and
the original compact product group has no boundary. All links and
three Lie directions are present in the sum. The full weighted
divergence consequently has exactly zero integral.

Strict positivity of the corrected polynomial gives its positive
integral with the same gauge weight. The crude lower constant
`epsilon exp(-12 r beta N^4)` follows from all `6rN^4` original
plaquette energies, each at most two. It is not identified as a
physical signal lower scale or as the signed fermionic partition.

The necessity argument is valid on the complete compact connected
link product. The fundamental Casimir for the stated generators is
`3/4`, so the product Haar Poincare constant is `4/3`. Comparing
the full maximum/minimum weighted densities gives precisely the
factor `exp(12r beta N^4)`. There is one such ratio, not its square.
On weighted mean-zero functions this gives the coercivity needed
for the weak Poisson equation. Its weak sign agrees with the
claimed equation. Smooth uniformly elliptic coefficients and
compactness give a smooth solution.

Polynomials in all quaternion coordinates are dense with their
first two derivatives on the embedded compact product: extend
smoothly to a neighborhood, use a smooth compact extension, and
apply derivative-preserving polynomial approximation on a box.
Rational perturbation of finitely many coefficients retains a
strict derivative error. Therefore a finite rational polynomial
can make the corrected insertion uniformly within half its
positive mean. This proves necessity and the variational identities.
It does not evaluate the unknown positive mean.

The auxiliary Poincare inequality is on the finite link manifold.
It is not a physical transfer spectral gap and cannot be counted
as such. Its exponentially bad constant also supplies no claim
of computational efficiency or regulator-uniform certificate degree.

## Exact finite decision and explicit example

The original tangent field on the complete quaternion sphere has
the correct factor one half and inverse-link signs. The gauge
action degree is four, the full two-gluino coefficient degree is
at most `12N^4+6`, and the two-history and four-history degrees
are at most `24N^4+12` and `48N^4+24`. These are conservative
total-degree bounds with every clover row retained.

For rational inputs the stated compact universal inequality is
a finite real algebraic decision problem with the full sphere
constraints. Sum-of-squares is explicitly only a sufficient
convenient certificate form; completeness is not incorrectly
assigned to a fixed-degree relaxation. At a computable coupling,
a true strict inequality persists on an enclosing rational
interval by compactness. The exact prescribed coupling is
therefore retained by the certificate search. Termination remains
equivalent to the unknown strict sign or witness being true.

For the auxiliary gauge example, the full link Laplacian of one
plaquette energy is three times its fundamental trace half.
Summing every plaquette in two histories gives
`3(12N^4-A(U)-A(V))`. Both the gradient-square drift and this
Casimir term cancel exactly in the corrected insertion, leaving
one. At period 36 the evaluated values are
`-60466175` and `60466177`, while the full integral is exactly
the positive square of the pure-gauge partition. The example
is clearly labeled auxiliary; no gluino or current contribution
is claimed for it.

## Actual replay and primary references

I ran the final author checker independently:

```
python -I -B tuning_continuation/integrated_tuning/verify_weighted_haar_sign_certificates.py
```

It passed all six declared groups and 4574 internal assertions.
The complete two-history period-three example contains 648 links
and 972 plaquettes and uses exact rational arithmetic. The result
also rejects the wrong two-history residual square with the
displayed exact opposite sign. Replays and individual assertions
are not additional scientific groups.

I opened the primary works at arXiv:1512.05599 and arXiv:1606.01153,
and Melrose's MIT graduate analysis notes. The general
stationary-generator method and compact elliptic inputs are
appropriately attributed. The original Wilson application and
independent-history accounting are distinct from claiming
novelty of those established mathematical methods.

The accompanying receipt pins the proof, checker, certificate
and source registry read in this review. No complete physical
period 36 Majorana integral was executed. Actual integrated
signs, mass witnesses and the all-cutoff limiting condition
remain unresolved.
