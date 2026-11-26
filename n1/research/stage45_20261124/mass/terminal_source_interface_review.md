# Independent AI review of the complete terminal source interface

24 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, mass/extraction agent. Reviewed author: the separately
tasked source agent. This is an AI mathematical and scope review,
not external human refereeing or formal verification.

Reviewed [complete_terminal_source_interface.md](../sources/complete_terminal_source_interface.md),
including its repaired exact density identities (14)--(17). The earlier
reference-normalizer review is
[terminal_reference_normalization_review.md](terminal_reference_normalization_review.md).

## Complete terminal integration and its scalar normalization

For an exterior monomial of degree \(r\), the complementary complete
Pfaffian has comass at most \(M^{n-r/2}\). In a unitary skew congruence,
this follows from the product of the relevant paired singular values;
the same bound on a decomposable wedge follows by orthonormalizing its
rows. Odd complementary degree gives zero. At row radius
\(h=M^{-1/2}\), its bound is precisely \(M^nh^r\). Summing each
complete exterior decomposition proves (2), including the empty
coefficient and saturation, without a physical inverse.

With \(Z_{\rm ref}\ge zZ_{\rm gauge}\), the full exponential series
therefore gives
\[
 |Z_{\rm phys}/Z_{\rm ref}-1|
       \le(M^n/z)(e^v-1).
\]
The test \(v\le\log[1+(2M^n/z)^{-1}]\) gives the stated nonzero
normalizer and the factor two in (8). The direct-polynomial version
(8a) is the same linear estimate and requires no global logarithm.
The reviewer checked that every source-free scalar compensation remains
inside this test; only a common field-independent vacuum factor can
cancel from the physical ratio.

For conversion to C10, its exact Gaussian density contributes the factor
\(2^n\) and the quadratic difference \(D+m-2I\). The full skew
congruence has \(n\) pairs of size at most \(M+2\), so its exterior
exponential norm at row radius two is at most
\(e^{4n(M+2)}\). Combining this with the actual correlated reference
lower bound, the positive scalar comparison and the physical lower
normalizer gives (11) with precisely \(2^{n+1}/z\). This is an
upper bound in the rotation-invariant exterior norm; it does not
assume invariance of the stronger canonical entry norm.

## The pointwise source translation, including the contact signs

Set \(s=R^{-3/2}\) only in this calculation. For the actual forward
block, shift the retained field by \(c_bsC^{-1}\eta\). Expanding the
complete skew quadratic proves
\[
 \mathcal D_j(\chi;\eta)
 =e^{s\eta^T\chi-c_bs^2\eta^TC^{-1}\eta/2}
               \mathcal D_j(\chi-c_bsC^{-1}\eta;0).
\]
The shifted density includes its entire interaction; it is not replaced
by its quadratic or mean. Final Berezin translation changes the contact
to the positive sign in the final-functional representative (12).
Thus (12) is valid only with the explicitly stated final integration.

Relative to the C10 factor \(e^{-\chi^TC\chi}\), the extra quadratic
change has linear coefficient \(-2c_bs\) and contact coefficient
\(c_b^2s^2\). Adding the displayed prefactor gives exactly
\[
 s(1-2c_b)=s/b,\qquad
 s^2(c_b^2-c_b/2)=-c_bs^2/(2b).
\]
These are both signs and factors in (15). An arbitrary complete row
changes in exterior norm by at most
\(c_bs(\sum_A\rho_A^2)^{1/2}\), because \(C\) is unitary and weighted
Cauchy--Schwarz applies before the coefficient sum. This proves (16)
and the fixed ultraviolet-independent radius enlargement (17).

## Decision and scope

Accept the repaired all-degree terminal interface and its explicit
normalizer and source-radius tests. No program was needed for the
identities checked here; this review does not claim to have rerun the
author's separate finite certificates.

The fixed terminal volume, positive final kernel width, signed reference
mass window, complete compact input norm and source dictionary are
essential hypotheses. The actual accumulated interaction, its mass,
and arbitrary transported local composites have not been shown here
to satisfy them. The result therefore does not close C14, C15 or B08.
