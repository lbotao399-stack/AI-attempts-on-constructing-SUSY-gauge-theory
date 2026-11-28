# Complete original current generator coefficients

Input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`, PR166.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
agent `/root/integrated_tuning`. Original Wilson–Majorana route,
unchanged B08.3 acceptance and score.

[The proof](original_flat_generator_jets.md) derives the exact first
nonzero weighted-Haar-generator derivatives of the original current
coefficients, then evaluates the complete `N=36` thermal spatial sums
at both signed mass-cap endpoints. Every original gauge variable,
spinor output, adjoint color, source term, centered time difference
and independent history remains.

The complete numerator and determinant generator coefficients are
nonzero. The exact source table is
[complete_original_spatial_cubic_product_table.json](complete_original_spatial_cubic_product_table.json),
with SHA256
`723cdb93be6b3ddea8bb721e01a29a4c8c6d47b7f8812890e81afcf861ad4c5b`.
It contains `5027` products after exact algebraic collection of every
original source and Wick term. There is no physical gauge-integral
evaluation or tuned-mass conclusion.

## Reproduce

The author used Python `3.12.14`, NumPy `2.3.5`, and SymPy `1.14.0`.
Run from this directory:

```sh
python3 -I -B verify_original_flat_generator_jets.py --check
python3 -I -B verify_complete_thermal_cubic_covariance.py --check
python3 -I -B verify_complete_thermal_cubic_covariance.py --negative-mass --check
python3 -I -B verify_original_spatial_cubic_seed.py --check
python3 -I -B verify_original_spatial_cubic_seed.py --negative-mass --check
```

The first checker verifies the complete local source algebra in five
groups, with `464` exact assertions. The thermal and spatial checkers
retain every one of the original `1679616` Fourier labels and every
one of the `46656` spatial sink sites. They use exact integer
arithmetic modulo the certified prime `100000081`; a nonzero residue
proves nonzero over the original rational Gaussian integers, without
claiming an ordered real sign. The table-generation calculation uses
exact Gaussian-integer matrices, independently of that modulus.

The complete certificates are
[positive mass](original_spatial_cubic_seed_positive.json) and
[negative mass](original_spatial_cubic_seed_negative.json).
The separate
[independent small-regulator replay](../acceptance/independent_small_period_cubic_replay.json)
checks the entire table against a direct all-color six-fermion
contraction with all four spinor outputs on a complete `N=3` thermal
lattice. It does not apply the distant-support generator theorem at
that smaller lattice.

## Separate real rational enclosure and its review

The parent subsequently certified real rational enclosures of these
same complete generator coefficients using a complete integer
covariance residual and exact integer spatial sums. Both endpoint
numerator coefficients and determinant coefficients are positive.
That statement concerns the generator coefficients at the flat
field; it does not give the required physical gauge-integrated signs.

The independent interval and normalization reviews are
[positive mass](independent_rational_seed_positive_review.json) and
[negative mass](independent_rational_seed_negative_review.json).
They recompute all error totals and rational enclosures exactly and
check every stored large integer spatial sum modulo the separate
prime `2147483647`. The latter is explicitly a consistency check of
those integers; the author calculation supplies their exact values.

Given the root's reproducible rational witness cache, run:

```sh
python3 -I -B review_rational_seed_independently.py --mass-sign 1 --cache-directory /path/to/witness/cache
python3 -I -B review_rational_seed_independently.py --mass-sign -1 --cache-directory /path/to/witness/cache
```

The [author receipt](author_receipt.json) records the actual commands,
hashes, failed drafts, corrections, and remaining acceptance gap.
