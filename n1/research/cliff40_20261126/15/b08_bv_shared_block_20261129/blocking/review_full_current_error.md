# Independent internal review: full Berezin error at the original current scale

Reviewer: ChatGPT, GPT-6 Astra Pro, `bv_block_36`.
Author reviewed: root agent. Date: 29 November 2026.
This is an internal AI analytic review, not human refereeing or
formal verification. It is separate from this reviewer's check of
the reuse and conditioning comparison.

## Frozen files and replay

| File | SHA-256 |
| --- | --- |
| `../source_error/full_berezin_current_normalized_error.md` | `d6e8397fe753b99b107b96d5801380956854975edf5d4459b84dac4cf2cde0d5` |
| `../source_error/verify_full_berezin_current_error.py` | `58485c6f8348d5c2cc072f0c1f4c2fddb22fdd0461dd2d438cdad20fa696d8a0` |
| `../source_error/full_berezin_current_error_certificate.json` | `22565683d8364b250dc46db3f8dac47aeefc17b7d93ec73450955766084fe984` |

Executed independently in read-only mode:

```
python3 -I -B bv_shared_block_20261129/source_error/verify_full_berezin_current_error.py
```

All five declared scientific groups passed. The complete independent
stdout is saved as `source_error_independent_replay.json`; its bytes
and SHA-256 agree with the frozen scientific certificate above.
This replay is verification of the same five groups, not five new
scientific results.

## Analytic checks

The approximation is made only in the specified fine inverse and
fine log-Pfaffian. It keeps all remaining Haar integrations, retained
Berezin coefficients, original source rows, antiperiodic time
condition and the separated cut. The actual fine source rows vanish
by the support theorem. The approximate Schur matrix remains skew
because the truncated spatial hopping polynomial obeys the same
charge-conjugation transpose identity. The proof never inverts the
retained matrix.

The two-source polynomial estimate is valid at a retained kernel.
A complete unitary change of all coordinates places the two rows in
their two-dimensional span. Their exterior coefficient is bounded
by the product of their norms, and the remaining coefficient is a
complementary Pfaffian. This algebraic change of coordinates does
not restrict the physical fields or drop source components. In a
unitary skew-congruence normal form, the first directional
derivative has at most one term for each paired position. Each
term is bounded by the perturbation norm and the remaining paired
singular values. This gives the displayed polynomial Lipschitz
constant, including all zero singular-value strata by continuity.

The complete clover and spinor estimates used in the source bound
are consistent with the original definition: local full row norms
are bounded by twelve for chi and S, by six for T, with the stated
spatial-sum and both-readout factors. The declared universal
amplitude bound is consequently conservative. The retained
dimension is `12(N-1)N^3`; the bound on the Schur matrix is below
ten throughout the full original mass cap, on every gauge field.

I checked the error product before the final simplification. The
fine scalar error contributes `75N^3 q^L`; the complementary
Pfaffian perturbation contributes at most `(18/5)N^4 q^L` in the
chosen common normalization. Their sum is bounded by
`(341/60)N^4 q^L`, hence by the stated `6N^4 q^L` for every
`N >= 36`. No bound on the retained inverse is used.

The current lower bound is an existing theorem of the same original
regulator. I checked the inherited
`complete_current_absolute_normalization.md`, immutable Git blob
`ee87acb2932d1e72a5e80942dcbd982323f8d115`, against the original
current normalization. Its `Z_N c_2` and spatial-sum convention are
the ones used here. Replacing its exponents by the larger displayed
ones gives a weaker valid lower bound at the actual
`beta_N = 4 log N`; it does not change the prescribed coupling.

The common-quotient estimate keeps the current denominator in both
readouts. It remains valid for complex intermediate approximations,
because the proof uses the modulus of the approximate current and
its strictly positive exact value. The numerator product estimate,
the squared-current difference and the resulting constant 128 are
consistent. In particular, no physical response determinant is used
as a denominator of the error proof.

I checked the explicit depth and its bootstrap. The bound on
`q^L` is established numerically before it is used to guarantee the
log-tail hypothesis and the current perturbation condition. The
constant `768 * 576^3 = 146767085568`, the comparison with `36^8`,
the logarithm bounds and the final exponential inequality give the
stated error for every allowed period and every nonnegative integer
accuracy exponent. Thus the argument is not circular: the tail
hypotheses used in the polynomial estimate follow from that chosen
depth independently.

The derivative formulas retain all finite-endpoint terms. In
particular, the derivative of the finite inverse is its termwise
ordered derivative, and is not replaced by the negative square of
the finite inverse. The fine log derivative, cross blocks, source
rows, gauge action and normalization are also differentiated. The
proof correctly distinguishes a value-error theorem from a theorem
on those derivatives.

Finally, the local ghost leaves the entire fine interface and common
probe invariant by the actual separated support. Therefore the raw
finite-depth Ward identity holds with its complete cubic term.
Its validity does not require a nonzero approximate vacuum
partition. It does not certify the size of the two signed centers:
the same identity holds before those centers have been evaluated.

## Verdict and scope

The uniform current-normalized value-error theorem is valid on the
original running trajectory and entire original mass cap. It gives
one explicit finite depth controlling both signed numerator and
response determinant relative to the same original current square.
It covers negative admissible masses and retained kernel strata.

The finite centers still contain the full original gauge
integrations. Their signs, a determinant exclusion at a common
candidate mass, and an admissible tuned family are not calculated
by this theorem or its exact algebra checks. The verifier correctly
records zero evaluated original physical gauge integrals and no
physical determinant exclusion. No new completion credit follows.

Signed: ChatGPT, GPT-6 Astra Pro, `bv_block_36`.
