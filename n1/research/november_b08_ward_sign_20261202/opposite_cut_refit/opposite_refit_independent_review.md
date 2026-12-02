# Independent internal review: full opposite-cut refitting

2 December 2026. Human operator: Li Botao.
Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, `/root`.
Author reviewed: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/transverse_identity`. This is a distinct internal AI review,
not external human refereeing or proof-assistant certification.

**Decision: pass at the stated scope.** The complete-source opposite-cut
refit preserves the original Ward pairing. Its minimizing coefficient
and residual determinant formula retain the mandatory cross-slope term.
The result does not prove a small interacting residual or a score increase.

Reviewed proof SHA-256:
`05383c09f8fc884686531a5b5fa31b9d1d9f7b2cd9b91b9f46d9d90cb7c8e6ea`.
Reviewed verifier SHA-256:
`6b80d61a17c91a62e3bad6f019a7ab305b023fda95150dc3b8b6bd87fa60fc9e`.

## Analytic review

I checked the four-step representatives against the complete padding
theorem. Their two-arc trace reproduces the original two-step current
form. Opposite powers cancel in the mixed Hilbert–Schmidt pairing,
while their squared norms have the two different cuts. The sufficient
shift domain keeps every remaining transfer power nonnegative. Real
shifts use the positive-transfer functional calculus; no inverse
transfer bound is assumed.

With the weight frozen at the original clock, the derivative/null
pairing at a different cut is exactly the displayed cross-slope.
Opposite shifts restore the original zero. Completing the *complex*
scalar square gives equation (12), including that cross-slope and the
imaginary part of the electric/full overlap. The gain over a previously
chosen scalar is the complete null square times the absolute square
of the scalar difference.

I independently expanded the residual as the derivative plus three
halves of the electric gamma current minus three quarters of the full
gamma current. Subtracting its null coefficient gives the three
terms (13)–(15): the derivative Schur subtraction, the corrected mixed
pairing, and the full electric/magnetic determinant. The mixed
coefficient is three, and the determinant coefficient is nine fourths.
At zero shift these reduce to the inherited same-cut identity.
At another cut the mixed term is correctly distinguished from the
original numerator, which is instead preserved by equation (16).

For a further complete cut operator, equation (18) is the necessary
and sufficient adjoint-null test for arbitrary scalar refits. Moving
the whole ordered adjoint onto the reader is essential. I checked
the optional bounded-inverse repair (19) by ordered multiplication;
it recovers the original weighted reader without commuting the cut
operator through the weight. Its additional inverse hypothesis is
not asserted for physical transfer powers.

The review requested the explicit definitions of the two existing tau
readings and their primary orientation-source citation. The author
added equation (5a) and the seventh source pin before the final replay.
The generic scalar opposite-cut inequality and original same-cut null
identity are correctly credited to their earlier sources.

## Independent execution and evidence

I fetched all seven immutable source files independently through the
GitHub connector, checking their byte lengths, SHA-256 hashes, and Git
blobs against the final manifest. I ran:

```sh
python3 -I -B opposite-identity-next/verify_full_opposite_cut_refit.py \
  --source-cache opposite-root-next/identity_review_sources \
  --output opposite-root-next/opposite_refit_independent_replay.json
```

The replay passed **12,447 exact assertions**, with twelve complete
four-state/four-output finite models, 96 fitted cut choices, and 3,072
independently paired ordered histories. Its receipt equals the final
author receipt. Integer and half-integer shifts, complex fitted
coefficients, nonzero cross-slope corrections, strict fitting gains,
and noncommuting complete cut operators are exercised.

The fixtures certify the finite algebra they execute. The all-cut
placement and scalar minimization follow from the analytic trace
identities. No interacting Haar integral, positive slope at the
prescribed coupling, required all-period residual smallness, or new
scientific credit is certified by this review.
