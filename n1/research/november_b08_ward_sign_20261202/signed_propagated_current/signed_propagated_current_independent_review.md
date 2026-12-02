# Independent internal AI review: signed propagated-current bound

2 December 2026. Task `cliff40-16`, Issue 150, PR292.
Human operator: Li Botao. Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/signed_current_form`. The reviewer did not author the signed
duality, two-anchor estimate, inward comparison, or their primary
checkers. This is a separate internal AI review, not external human
refereeing or formal proof-assistant certification.

**Disposition: PASS at the stated scope.** The complete original
opposite-cut Ward pairing has the stated one-sided bound, without a
positive-Ward-weight premise. The current-normalized microscopic
smallness required to make the endpoint negative remains unproved.
No score increase is justified by this theorem alone.

## Analytic review

I independently checked the six-step padding. The coefficient of the
complete differentiated four-step source is
`(lambda_r^2-lambda_s^2)/2`; the padded current has the two additional
outer factors on both sides. After inserting the two original thermal
arcs, its derivative multiplier is precisely
`(lambda_r/lambda_s-lambda_s/lambda_r)/2`. This real multiplier is
selfadjoint in the original positive marked-source form. It commutes
with the complete output matrix, including when that matrix is
indefinite. The domain `2|k|<=t-6` leaves all six-step arc exponents
nonnegative. No bounded inverse of the complete transfer is used.

The two original anchor pairings are exactly
`-G_+(t)^2+(partial_0^c c_1(t))^2` and zero. Opposite shifts preserve
both values because their real powers cancel in the full paired
trace. The whole first vector is the original propagated current
multiplied by its fixed original reader. Its ordinary squared norm is
`[G_+^2+(partial_0^c c_1)^2]c_2+2G_+(partial_0^c c_1)c_1` at the
reader cut. The theorem never treats an indefinite Ward form as a
positive norm.

I independently inverted the complete two-by-two derivative-current
Gram and verified both complex square subtractions. Its strict
positivity follows from a nonzero original current transition and its
complete coherent reverse: both thermal weights are strictly positive,
and the reversed gamma reading changes sign. This works for the
derivative's negative coherent-adjoint sign as well. The signed center
is exactly minus the real first coefficient times
`G_+^2-(partial_0^c c_1)^2`; its sign is never discarded. The reader
square subtraction is the displayed squared anchor times the first
diagonal entry of the inverse Gram. Ordinary Cauchy–Schwarz applies
only after those two complete scalar square completions.

Subtracting a complex scalar times the original null reader changes
only the second coefficient. The complete residual after the two
subtractions, the signed center and both remaining norms are unchanged.
Subtracting a scalar times the original current changes the first
coefficient and has exactly the nonzero paired center displayed in the
proof. There is no additional unproved null direction.

The companion inward-current theorem was also independently reviewed
by this reviewer; its quantitative lower bound is accepted at its
stated scope in `inward_current_independent_review.md`. It permits
the scalar signed refit but does not make the full Ward form positive.
The final endpoint criterion correctly retains the sign of its
original derivative quadratic form.

## Fresh-source replay and separate algebra

I freshly fetched every immutable source needed by the signed proof,
including the helper verifier, and verified Git blobs, byte lengths
and SHA-256 before loading it. The accompanying source readback
receipt records all seven provenance records used across the two
reviews, with six distinct blobs. The primary signed checker passed
**11,700 new assertions**, separately reporting **15,360 inherited
coherent-source assertions**, **75 opposite-cut cases**, and **5,120
independently paired history terms**. The replay receipt is byte for
byte identical to the author's receipt.

I additionally wrote `review_verify_signed_pairing_and_inward.py`.
Its signed portion independently verifies the universal complex Gram
inverse, both full square subtractions, the signed center, complex
null-refit invariance, six-step polynomial padding, opposite powers,
and strictness from the two complete thermal orientations. Its
separate combined receipt reports the actual assertion count; those
checks must not be counted twice across these two reviews.

Commands actually run:

```sh
python3 -I -B signed-pairing-next/verify_signed_propagated_current.py \
  --source-cache signed-current-form-next/independent_source_cache \
  --output signed-current-form-next/signed_propagated_current_independent_replay.json
python3 -I -B signed-current-form-next/review_verify_signed_pairing_and_inward.py \
  --output signed-current-form-next/signed_pairing_and_inward_independent_algebra.json
```

The machine review receipt binds the reviewed proof, primary checker,
source manifest, author receipt, independent replay, and separate
review algebra. Every original spinor output and both histories are
retained. No interacting physical Haar integral or new scientific
credit is asserted.
