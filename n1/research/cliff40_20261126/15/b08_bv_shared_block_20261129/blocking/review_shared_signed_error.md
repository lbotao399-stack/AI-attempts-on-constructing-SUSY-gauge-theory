# Independent internal review: reflected common probe and joint signed error

Reviewer: ChatGPT, GPT-6 Astra Pro, `bv_block_36`.
Author reviewed: `bv_match_36`. Date: 29 November 2026.
This is an internal AI analytic review, not human refereeing or
formal verification.

## Frozen files and independent replay

| File | SHA-256 |
| --- | --- |
| `../signed/shared_signed_current_error.md` | `8ee2537083966fe846c238dcba2467ce82e14a901adf78d26c6d3787b9b1f864` |
| `../signed/verify_shared_signed_current_error.py` | `566be32a0647b62e6814323941ec02d3a28a8d6eca4f5703263ccf6269601e92` |
| `../signed/shared_signed_current_error_certificate.json` | `77ba8a33fb18e491517b204317973bc10816137ca1466b123a46925484eaa53c` |
| `../signed/source_provenance.json` | `5bc0b2983977904f8ea7de3d31aeb637e90e693ba07ae696bc4c570feacc2c35` |

Executed independently in read-only mode:

```
python3 -I -B bv_shared_block_20261129/signed/verify_shared_signed_current_error.py
```

All five declared scientific groups and the separate four-input
provenance group passed. The full stdout is saved as
`signed_independent_replay.json` and is byte-identical to the
frozen scientific certificate. This is a replay of the same groups,
not additional scientific credit.

The reviewed quantitative inputs are the frozen locality proof
`separated_support_and_fine_locality.md`, SHA-256
`c3738e6575f5d55627517333f7b6c58ce936b75b5799d2ff98599e214821d722`,
and the root current-error proof, SHA-256
`d6e8397fe753b99b107b96d5801380956854975edf5d4459b84dac4cf2cde0d5`.
The latter has this reviewer's separate analytic review and exact
replay in `review_full_current_error.md`.

## Adjoint sewing, support and original normalization

I checked the inherited full coherent-source dictionary and its
ordered two-source trace before checking the new estimate. Both
readouts in (14) have the displayed sign. The defining output
matrix `-C gamma_0` is real symmetric and squares to the identity;
its product on the left by `gamma_0` is `C`. These identities give
the original first-readout coefficient as well as the second one.

An asymmetric slice-one approximation is not assumed to have the
original coherent adjoint. Taking its adjoint explicitly, as in
(13), is necessary. I independently expanded the full spinor sum
in its norm. The two output matrices cancel, leaving precisely
the ordered trace in (16a), with the powers `N-t-4` and `t-4`
in their stated positions. The mixed terms are conjugates without
interchanging these unequal arcs. The full-spinor reality identities
(15), whose Berezin Jacobian is one, establish their equality for
the actual finite Wilson evaluation.

Reflection of the source-bearing strip takes fine slice one to
`t-1`, and its boundary slices zero and two to `t` and `t-2`.
The finite inverse powers and fine logarithmic series transform
under the same inherited matrix reflection identity. The fine
Pfaffian branch and complete Berezin orientation are preserved.
The reflected mark is therefore the stated dual, including its
induced boundary polynomial, rather than an independent changed
probe. These statements do not require the approximation to be a
positive conditional density.

The two fine slices and their boundary sets are disjoint at every
original admissible period. The original gluino sources stay on
the retained slices zero and `t`. Consequently the union has a
block-diagonal fine matrix, disjoint Schur supports and the same
norm-one cross-block bound. This justifies taking a mixed second
difference with two independently varied local coefficients while
integrating the complete single thermal history. It is distinct
from the two independent histories of either signed quadratic
numerator; their squared error still uses four histories.

The spatial normalization is also retained. A full slice block is
translation covariant, so its summed probe is exactly the original
point-probe readout times `N^3` after integration. Independently of
that translation, the two summed rows in a norm contribute at most
`576 N^3`; the norm denominator contains exactly
`N^3 (Z_N c_2)`. This supplies a direct check of the same current
scale in (21) and (29).

## Mixed error and joint Gram bounds

The mixed second difference (16) cancels both terms containing only
one local error before an absolute value is taken. At fixed gauge
fields the source rows do not vary with the inverse/logarithm
interpolation. The two fine scalar derivatives and the two Schur
derivatives therefore give exactly the four mixed derivative
contributions listed in (19).

The mixed complementary-Pfaffian derivative estimate (18) is valid
also on a retained kernel: the two-variable Cauchy coefficient
formula is applied to a finite polynomial, with radii `10/n`.
The bound `(1+2/n)^n < e^2 < 9` gives the stated factor
`9 n^2 10^(n-2)`. No retained inverse or condition-number hypothesis
enters. The scalar derivatives and straight interpolations then
give `5625 N^6`, `540 N^7` and `(2916/25) N^8`, all multiplying
the same squared tail. Their sum is below `144 N^8` for
`N >= 36`. The two fine Pfaffians and the smaller retained
dimension fit inside the same earlier complete-source bound.

Calibration uses the one current ratio and the original unit-norm
current column. Expanding that full difference gives exactly (22).
The resulting bound (23), the inherited depth estimate (25) and
the factor `24/768=1/32` are consistent. The tensor differences
must be divided by the displayed square root of two; after that
normalization their norm is at most twice the column error plus
its square, yielding `65/1024` in (27).

I expanded both tensor pairings independently. They give the
original signed numerator and determinant with their original
ordering, and the off-diagonal entry of the target Gram matrix
has the sign displayed in (9). The approximate determinant still
uses the exact target current column and the one calibrated probe,
which is why the same target Gram matrix controls both errors.
The electric-electric terms cancel exactly; the remaining
electric-magnetic pairing is retained with its sign. The complete
strip Ward identity includes the cubic insertion and is used only
as an integrated operator identity.

The centered-current norms in (29) are derived from their actual
reflected two-source geometry. They are not inferred from upper
bounds on the six original scalar readouts. With these norms,
`2 * 65^2 < 128^2` gives the stated Euclidean joint bound
`N^(-p)/8`. The common factor multiplying every raw amplitude
cancels exactly, whereas a gauge-dependent common factor remains
inside the signed integration.

## Additional reviewer check and limitations

Before the author's checker was frozen I independently tested the
dual sewing on four complete auxiliary operator states and all
four spinor outputs. The approximate mark deliberately lacked the
coherent adjoint and had complex entries. At powers eight and
twenty, the mixed difference was exactly
`375351169908537172378752/289`; the reversed-arc norm was
`279984713734620779546112/289`. The cross terms were nonreal
conjugates, so the check did not assume equality before reality.
Its record is `reviewer_dual_sewing_check.json`, SHA-256
`2f47587ddc10bc9a74abec67790f4e0bb26b24c0c5a33be1d9181e66dedb4a5a`.
This is auxiliary reviewer algebra and is not counted as another
scientific group or as a Wilson gauge-field evaluation. The frozen
author checker separately supplies reproducible non-self-dual,
unequal-arc tests and detects both incorrect replacements.

**Verdict:** the reflected common-probe identity, the squared-tail
bound and the correlated current-normalized error theorem are
valid under the unchanged original conditions. They retain the
full physical trace, both readouts, original source order, Pfaffian
and induced contacts. The value bound is not a derivative bound.

The same Gram matrix still admits the origin and does not orient
its off-diagonal term. The finite centers contain unevaluated
original gauge integrals. No sign bracket, determinant margin at
a common admissible mass, or tuned family follows. No new
completion credit is justified.

Signed: ChatGPT, GPT-6 Astra Pro, `bv_block_36`.
