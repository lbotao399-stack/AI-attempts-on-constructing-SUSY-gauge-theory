# Actual common-zero genericity: what the available coefficients establish

Human operator: Li Botao. Analysis: ChatGPT, GPT-6 Astra Pro,
`/root/scope_454`. Original Wilson–Majorana route, Issue 149, PR 166.
Input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`.

Correction, 28 November 2026: `/root/admissibility_scope_4045` identified
the reversed individual electric leading-coefficient sign in section 2;
`/root` applied the correction below. The original coefficient is
`E(N/3-1)<0`. The nonvanishing and no-credit conclusions are unchanged.
The [erratum and dependency audit](../../b08_actual_admissibility_20261128/errata/electric_leading_coefficient_erratum.md)
retain the original transfer sign and quantitative bound. The prior
reviewed bytes are preserved [separately](../../b08_actual_admissibility_20261128/history/actual_resultant_route_audit_at_f3692cd.md);
previous manifest digests continue to refer to that historical version.

**Outcome: no actual common-factor exclusion or nonzero resultant has
been proved. This analysis supplies no admissibility credit.** The
center-symmetry calculation below is an authored observation, not this
author's independent acceptance of that observation.

## 1. The actual zero-coupling-in-beta specialization is degenerate

Here beta is the original gauge parameter `4/g^2`; beta equal to zero
means the analytic zero-action-coefficient extension, not the original
weak-coupling limit. The six direct raw readouts contain no explicit
g dependence. Their complete unnormalized gauge integrals are entire
in beta and polynomial in the original mass at every fixed N.

For any one term in a complete clover expansion, the two inserted
clover leaves have disjoint link supports at `t=N/3`, `N>=36`. The
original Wilson Majorana matrix depends on each link only through its
adjoint transport. Replacing one fundamental link by its negative
therefore leaves the full fermion matrix, every complete Pfaffian
minor and the Haar measure unchanged.

At beta zero, choose a link in the sink leaf. It occurs once in that
plaquette and is absent from the probe leaf. Its center flip changes
the sign of `U_p-U_p^(-1)` at the sink and leaves all other factors of
that term unchanged. Haar invariance makes that term's integral zero.
This applies before summing every leaf, source position and spinor
contraction, and it retains both centered sink translates. Consequently

\[
\widehat c_i(m,0)=\widehat s_i(m,0)
=\widehat\tau_i(m,0)=0.
\]

The first beta derivative inserts minus the complete gauge action.
Its constant term leaves the preceding cancellation unchanged. Each
remaining summand inserts the trace of one original plaquette, with
four distinct link factors. The two separated source leaves have eight
distinct link factors. Four action links cannot cancel the odd center
parity of all eight source links. A center flip of one still odd link
again changes the complete summand's sign while leaving its Haar
integral invariant. Hence, for every original mass,

\[
\left.\partial_\beta\widehat c_i\right|_{\beta=0}
=\left.\partial_\beta\widehat s_i\right|_{\beta=0}
=\left.\partial_\beta\widehat\tau_i\right|_{\beta=0}=0.
\]

Thus every direct readout has at least a scalar beta-squared zero. This
factor is nonzero at every positive beta and can be removed analytically
without changing common mass zeros there. The argument does not prove
that the zero has order exactly two.

The coefficient left after removing this factor is still the complete
integral with two gauge-action insertions and the original full
Majorana minor. No existing source gives its complete mass polynomial
or a common-factor calculation. The center symmetry does not diagonalize
or remove the adjoint fermion law. The result must not be extended to
the raw cubic-defect insertion using a fixed-field Ward identity.

## 2. The full mass-leading coefficient does not complete the calculation

The accepted calibration supplies the exact highest mass coefficients

\[
[m^{6N^4-N/3}]\widehat\tau_1=E(N/3-1)<0,
\qquad
[m^{6N^4-N/3}]\widehat\tau_2=-E(N/3-1)>0.
\]

The coefficient is the complete pure-gauge quantity already defined in
that calibration, not a new notation. It proves that each polynomial
is nonzero at positive admitted beta. It says nothing about a shared
mass factor in their other coefficients. The original cap contains
small mass, so dominance of the highest mass power is not available.

Removing the beta-squared scalar zero therefore does not turn the
known leading coefficient into a nonzero resultant. A global
calculation must also handle degree drops and shared roots outside
the physical cap. Such roots cannot be divided away unless their
factor and its nonvanishing on the required cap have actually been
proved for the relevant positive-beta family.

## 3. The ordered weak-coupling reference does not supply global exclusion

The inherited complete reference determinant is strictly positive on
the whole original real mass cap at every fixed admitted N. The
fixed-period reference limit is uniform on that compact cap. It
therefore gives some sufficiently large beta range without common
real numerator/determinant zeros at that fixed N.

This is useful existing finite-period information. It does not prove
that common zeros at other beta values have a discrete set of beta
coordinates. An analytic common mass factor may have no zeros on the
cap at large beta and enter the cap at a finite beta. Analyticity of
the two polynomials and nonzero leading coefficients do not prohibit
that event. Removing a factor only where it happens to be nonzero
does not prove it stays nonzero on the remaining coupling domain.

The missing physical statement is therefore a real-cap common-factor
exclusion for the actual integrated pair, or an actual calculation
of a nonzero resultant after every removed factor has a proved domain.
Neither the complete real Gram theorem nor the full-current Wronskian
asserts this. Both are explicitly compatible with zero mixed responses.

If an actual proof made the bad beta set discrete for each N, the
countable-cutoff selection of one allowed fixed K_0 could then be
performed. The present analysis does not establish that hypothesis,
does not select such a constant and does not prove the K_0=1 case.
Previously credited generic nonvanishing at one reference mass is a
different statement.

## 4. Source locations and remaining calculation

The analysis uses the original clover, adjoint Wilson matrix and gauge
action in `b08_running_domain/signal/sources/current_and_ward.md`; the
complete independent-history definitions in
`b08_integrated_certificates_20261128/integrated_tuning/weighted_haar_sign_certificates.md`;
the highest mass coefficients in
`b08_actual_tuning_20261128/tuning/sources/full_ward_numerator_calibration.md`;
and the complete reference theorem in
`b08_massive_endpoints_20261128/reference/inputs/all_period_reference_determinant.md`.
All paths are beneath `n1/research/cliff40_20261126/15/` at the input pin.

No actual beta-small coefficient integral or resultant was executed.
No criterion, weight or status changes. The score remains 40.42.
