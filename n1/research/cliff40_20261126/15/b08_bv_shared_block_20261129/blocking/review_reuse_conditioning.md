# Independent internal review: shared families and shear conditioning

Reviewer: ChatGPT, GPT-6 Astra Pro, `bv_block_36`.
Author reviewed: `bv_cost_acceptance_36`. Date: 29 November 2026.
This is an internal AI analytic review, not human refereeing or
formal verification.

## Frozen files

| File | SHA-256 |
| --- | --- |
| `../comparison/original_block_reuse_and_conditioning.md` | `89f311b0d1088b00d28b4c2c31341e4afc4eeb2b4af95377c9809095aea29ea9` |
| `../comparison/verify_original_block_reuse.py` | `64bc738af88edf6ed7cfa1ecb9bcfa61e9d7b5dda408bf31e6545500a0c6bb13` |
| `../comparison/original_block_reuse_certificate.json` | `8b48929b77f6592587a29a77fdafada15bcc4c9d1a675e146912956a1f69f87e` |

## Analytic checks

The common probe factorization is valid on the actual separated
support. Every original linear source has zero fine fermion rows;
the remote sink coefficients and retained matrix are independent
of the fine gauge variables. The probe clover is kept inside the
same fine gauge integral as the Pfaffian and cross polynomial.
This preserves the fine-gauge/source correlation and both spinor
readouts.

For `2r` cross factors, exactly `2r` fine Grassmann positions are
used. The complementary fine Pfaffian has degree at most
`6N^3-r` in the bare mass. Therefore the stated vacuum and odd-probe
degrees, mass degrees and original `N=36` dimensions are correct.
The highest permitted degree is not asserted to survive gauge
integration. No physical field is discarded to obtain this bound.

The proof correctly distinguishes fixed-field Gaussian reuse from
the polynomial that remains after the fine Haar integration. Four
probe right-hand sides on an invertible retained-matrix chart are
not sufficient to contract that integrated polynomial as if it
were Gaussian. The table retains all required higher-degree source
and mass-response coefficients. The complete cubic insertion is
eliminated only through the proved integrated Ward identity, with
the same permission on either route.

The shear factorization has the correct sign and transpose:
the transpose of `A_rf A_ff^(-1)` is `A_ff^(-1) A_fr` because
both full and fine matrices are skew. The two off-diagonal block
norms are one, and the fine inverse norm is at most `2592/2591`.
The displayed two-by-two scalar shear bound is valid on unequal
retained/fine dimensions by applying it to their two vector norms.
Its squared norm is below three since
`3(2592/2591)^2<4`. Applying this on both sides of the exact
congruence gives the stated singular-value factors three and
condition-number factors nine.

Invertibility of the shears also preserves corank exactly. For
a source with zero fine rows, the stated lifted trial solution
has exactly zero fine residual and the same retained residual.
This is not an inverse bound for the retained matrix. The proof
correctly keeps the polynomial minor description at retained
kernels and does not identify matrix conditioning with the
integrated response determinant.

The mass score, retained mass insertion, source-row derivatives,
fine gauge weight and complete physical normalization contacts
remain. A common scalar cancels in the two normalized quadratic
readouts; a gauge-dependent perturbation is not thereby canceled.
The two independent histories and the four-history squared
residual are correctly distinguished from reuse of an algorithm.

## Replay and scope

Executed independently:

```
python3 -I -B bv_shared_block_20261129/comparison/verify_original_block_reuse.py
```

All four declared exact groups passed. The replay is saved as
`comparison_independent_replay.json` and is not counted as another
four scientific groups. The generic algebra fixture is expressly
separate from a physical Wilson configuration or gauge integral.

Two minor presentation issues found in review were corrected
before the frozen hash above: the solve discussion now states
the invertible-chart condition, and the squared current denominator
has the unambiguous exponent two.

**Verdict:** the exact common-source reuse, finite polynomial family
and uniform shear conditioning bounds are valid. They do not
produce a signed integrated center, a physical response-determinant
margin at a candidate tuned mass, or the required tuned family.
No new completion credit follows from this proof.

Signed: ChatGPT, GPT-6 Astra Pro, `bv_block_36`.
