# Independent analytic review: exact temporal source reconstruction

29 November 2026 UTC. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, delegated agent `/root/block_bracket_33`.
Author reviewed: `/root/transfer_bracket_33`.
Issue 149, original Wilson–Majorana B08.3. Input: PR 213,
`066aca08ef3b653ea76d64cfd999979e05a1c9ae`.

**Decision: accepted within the stated finite-regulator scope.**
The complete temporal reconstruction, same-signal quadratic inequalities,
composition and support accounting are correct. They provide no signed
Ward endpoint, determinant exclusion, regular small residual or tuned
family. New acceptance credit remains zero.

This is a distinct internal AI analytic review, not external human
refereeing or a formal proof-system certificate. The reviewer authored
the separate Gaussian-block scope note but did not author the temporal
reconstruction theorem.

## 1. Frozen reviewed artifacts

| Artifact | SHA-256 |
|---|---|
| `transfer/complete_temporal_source_reconstruction.md` | `f134dea2528edf38f6a771ca3d34fb34b10cf1dd92236189faebe9e193ec0f40` |
| `transfer/verify_temporal_reconstruction.py` | `6a596e7809b024ea61374c12529a3e9cbbb5d88da852f9fcc1837a0341a659f6` |
| `transfer/temporal_reconstruction_checks.json` | `a931ecf136ad94de2b0168b9f74e9e6e8774404110fd1d542b217116ca63ef19` |
| `block/verify_temporal_reconstruction_review.py` | `8322c22dfba9042fc9141cc61b9850405669c02a38424cbbcdd4f5981652d00f` |
| `block/temporal_reconstruction_review_checks.json` | `31ecb6d05fc9e1caa0a92f79e1e85df0e8d1df8ba4c927bf224632f2e60cb446` |

The author's seven exact source-blob checks passed on replay. Their
provenance is recorded separately from the scientific method groups.
The review applies to the frozen proof bytes above; a scientific edit
requires renewed review.

## 2. Fourier normalization and operator domain

The positive kernel in proof (3) has total mass \(1/3\).
Independently substituting \(u=\tanh(\pi s/6)\) gives

\[
\frac{\sqrt3}{4\pi}
\int_{-1}^{1}\frac{4\,du}{3+u^2}
=\frac{\sqrt3}{4\pi}\frac8{\sqrt3}
\arctan(1/\sqrt3)=\frac13.
\]

For positive \(E\), the two poles of
\(e^{3iEz/\pi}/(\cosh z+1/2)\) in the height-\(2\pi i\) contour
are \(2\pi i/3\) and \(4\pi i/3\). Their complete residue contribution is

\[
2\pi i\left[
\frac{e^{-2E}}{i\sqrt3/2}
+\frac{e^{-4E}}{-i\sqrt3/2}\right]
=\frac{4\pi}{\sqrt3}(e^{-2E}-e^{-4E}).
\]

The translated upper edge supplies \(e^{-6E}\), so division by
\(1-e^{-6E}\), followed by the displayed rescaling, gives

\[
\frac{\sinh E}{\sinh(3E)}
=\frac1{3+4\sinh^2E}.
\]

Evenness and the direct zero-frequency integral cover every real
energy, including zero. The multiplier is strictly positive at every
finite transfer-energy difference. There is no source-sector deletion.

The final text correctly distinguishes weak or vectorwise strong
integration for an arbitrary bounded operator from Bochner integration
in Hilbert–Schmidt norm on the weighted columns. Strong continuity of
unitary conjugation in Hilbert–Schmidt norm follows by finite-rank
density. The integrable kernel and its mass justify the latter integral.
No norm continuity on the entire bounded-operator algebra is assumed.

The transfer is injective and positive, so its imaginary powers are
unitary despite accumulation of eigenvalues at zero. No inverse-transfer
bound is used. The unitary change between the kinetic and
density-centered representatives transports the transfer and every
marked source together, preserving gauge action and the physical trace.

## 3. Exact powers and the original thermal geometry

Relative to the complete source column in proof (2), a matrix element
of the fine difference in (8) has factor

\[
\frac{\lambda_r^2-\lambda_s^2}{2\lambda_r\lambda_s}
=\sinh\log(\lambda_r/\lambda_s).
\]

The three-step difference has factor

\[
\frac{\lambda_r^6-\lambda_s^6}{2\lambda_r^3\lambda_s^3}
=\sinh\!\left(3\log(\lambda_r/\lambda_s)\right).
\]

Their quotient is exactly the Fourier multiplier. This checks the
positions of every transfer power, the two relative signs and both
unequal thermal arcs. The integral reconstructs the original fine
difference with zero error. It does not replace that difference by
one third of a new coarse current.

For \(N\ge36,\ t=N/3\), the wider mark's exponents satisfy

\[
(t-8)/2\ge2,\qquad (N-t-8)/2\ge8.
\]

Bounded original marks and the inherited trace-class estimates give
the required Hilbert–Schmidt products. Odd admitted periods cause no
difficulty because positive real transfer powers are defined.
The times \(t-6,t+6\) used in the norm identity remain separated.

Three-to-nine composition follows by multiplying the complete
multipliers. The text correctly requires a width-twenty strip,
\(t\ge20\) and \(N-t\ge20\), before using a nine-step separated
mark. It does not assert that mark at \(N=36\). The exact residue
powers in (15) retain the original fine cut when \(N/9\) is not
an integer. The proof supplies no real-space local-action closure.

## 4. Same-signal positivity and its exact limits

On the complete weighted Hilbert–Schmidt space, the integral is
selfadjoint. Its positivity follows from the strictly positive
Fourier multiplier, not merely from positivity of the integration
kernel. Consequently its quadratic form is positive on a nonzero
source and at most one third of that source's squared norm.

For the actual current, the denominator is exactly

\[
N^3Z_Nc_2(t).
\]

The strict upper inequality in (9) uses the separately inherited
physical noncommutation theorem. Both real thermal weights have
strictly positive spectral values, so a nonzero off-diagonal current
matrix element contributes to the strict deficit at the stated cut.
There is no unmarked partition ratio or shortened thermal trace.

The Jensen calculation is correct. The full-current mean of
\(\sinh^2E\) is

\[
\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}.
\]

Convexity of \(1/(3+4u)\) yields precisely (10a).
The pointwise deficit bound

\[
\frac13-\frac1{3+4u}\le\frac{4u}{9}
\]

gives (10b). Applying the norm contraction to the three-step
difference produces the factor \(1/9\) in squared norms and,
after the exact source dictionary, the denominator \(36\) in
(12). None of these bounds proves that the current's complete
energy-difference moment is small or evaluates it at
\(\beta_N=4\log N\).

The universal operator norm \(1/3\) is sharp: a nonzero commuting
source attains it. The actual current has a strictly smaller
quadratic ratio by the imported noncommutation result; no
uniform strict deficit is asserted.

## 5. Complete Ward defect, Pfaffian and parameter response

The added source `full_ward_defect_adjoint.md`, blob
`fe4608211f6a5f446ec334451e326bb1cb7d63e3`,
equations (14)–(15), gives exactly the physical strip identity
used in proof (19a). It is an identity after complete interior
gauge and Majorana integration between physical boundary states.
The proof correctly does not turn it into an unintegrated
coincident-source polynomial identity.

The point-split cubic term, coherent contacts and full Pfaffian
are retained in this supplier. Applying the reconstruction to
the full \(S_0\) strip gives (19b) with the original padding
\(TT_\chi T\). Directly substituting
\(s_i+b_i+mc_i=0\) and
\(s_1=\partial_0^c c_2-2\tau_1\),
\(s_2=\partial_0^c c_1-2\tau_2\)
verifies both identities in (19c), including their mass signs.

These identities expose two mixed complete-defect terms. Positivity
of the filtered current self-pair does not orient either term or
the complete electric response pair. Products in \(P\) and
\(\widehat\delta\) still contain separately integrated amplitudes.
The argument retains two histories in each product and four
in a squared residual.

The proof uses the exact original transfer/Berezin functional.
It does not substitute an absolute Pfaffian. A parameter derivative
of the filter would differentiate both imaginary powers and the
source. The final text explicitly makes no estimate for these
separate derivatives. The fixed-parameter reconstruction does not
supply a frozen-transfer mass slope. Original coefficient bounds
remain regularity input only.

## 6. Independent method checks and sign counterexample

The independently authored reviewer verifier imports none of the
author's implementation. Its three exact groups use rational
arithmetic and enumerate all 64 occupations of six canonical
modes. The full four-output coherent source square trace is 384.
Combined with all three auxiliary transfer states, this is the
full 192-state method system.

At \(N=36,39,42\), the checks retain both thermal orientations,
all zero-energy source terms in the norm fixture, the original
partition and all three residue classes. They verify the exact
reconstruction, same-signal Jensen and deficit inequalities,
and complete fine/coarse centered norms. The method has no
SU(2) gauge integration.

A separate full-source pairing check realizes

\[
-1
\quad\longmapsto\quad
\frac4{21}-2\frac{16}{273}
=\frac{20}{273}>0.
\]

The complete centered coarse source can be obtained from an
antisymmetric original source without removing any state. This
independently verifies the stated failure of a general inference
from an unfiltered coarse mixed sign to the reconstructed fine
mixed sign. It is not an actual Wilson endpoint.

The reviewer checks also differentiate a mass-dependent rational
transfer ratio and detect the nonzero missing term if the filter
is frozen. They prove no physical modular-derivative norm bound.

The reviewer program passed **3 exact method groups, 132 internal
assertions**. The author's six-group replay also passed. These
are auxiliary method checks and source-byte audits, not evaluations
of the original \(N=36\) integral or asymptotic-family certificates.

## 7. Acceptance conclusion

The new statement is the exact complete temporal reconstruction
and its quadratic normalization on the same original separated
signal. The positive transfer, coherent source dictionary, current
noncommutation, absolute normalization and full strip Ward
identity are inherited and are not credited again.

The reviewed packet supplies none of

\[
P(m_-)<0<P(m_+),\qquad
\widehat\delta\ne0\text{ on a candidate bracket},\qquad
\widehat\delta(m_N)\ne0,\quad
N\left|P(m_N)/\widehat\delta(m_N)\right|\longrightarrow0.
\]

No actual endpoint or tuned-family leaf is completed. The reviewed
score remains \(1011/25=40.44\), and the requested \(40.46\)
is not attained by this theorem. The original criteria and ledger
remain unchanged.

