# Verification scope: complete local Haar tensor

Run the read-only replay from this directory:

```bash
python3 -I -B verify_structured_haar.py
```

The `--write` option regenerates the three frozen generated files. It
does not change source inputs or any scoring ledger.

## Five exact groups

The frozen run passed five exact groups with 19438 assertions. The
group count records the divisions below; it supplies no completion
credit under the original physical acceptance criteria.

1. **Complete Wilson source and jet polynomial.** Check the explicit
   Clifford and charge matrices, the original twelve-coordinate fine
   Wilson formula, the unit-quaternion adjoint relation and all 2048
   even-source coefficients. At the exact unit quaternion
   `(1/5, 2/5, 2/5, 4/5)`, compare every coefficient against independent
   multiplication of the complete Grassmann Gaussian. Compare every
   mass derivative against the complete mass insertion, and every
   selected left-link derivative against the complete gauge insertion.
   For every source coefficient and each of the three original left
   link generators, compute its exact Haar total derivative and obtain
   zero. The point check tests orientation and differentiation; the
   complementary-Pfaffian identity supplies the polynomial proof.

2. **Full open source Haar tensor.** Retain all 66 ordered two-source
   coefficients, form the common 35-monomial Haar matrix and its entire
   66 by 66 Hermitian contraction, and independently integrate every
   one of its 2211 upper-triangular entries by multiplying the complete
   polynomials. Check the exact positive diagonal factorization of the
   common moment matrix, rank nineteen of the coefficient array, and
   the 450 negative real upper-triangular entries. Execute the specified
   sparse contraction with reuse and compare every output exactly.

3. **Auxiliary all-spinor bilinears.** Retain all 48 two-source spinor
   entries for three clover-form boundary source families. Keep all
   four output spinors, all six clover planes and both original trace
   functionals. Evaluate all twenty-one independent Haar pairings and
   the thirteen-pattern subset. Check every required Haar monomial
   against its independent factorial-free recurrence. Compute the six
   means and the two products of independent-history means; verify that
   sharing their gauge variable changes both products. Record exact
   positive and negative terms before their signed cancellation.

4. **Full link, mass and normalization contacts.** For all 48 spinor
   entries, compare the derivative of the full polynomial with action,
   sink-row and probe-row terms. All 48 action terms and all 48 combined
   row contacts are nonzero. Check the total Haar derivative. Contract
   the full mass jet and record the derivatives after dividing the
   auxiliary independent-history products by the square of the same
   auxiliary `fixture_c2` mean. The normalization contacts are nonzero.
   This auxiliary check does not supply the original physical current
   normalization or original cubic-current coefficients.

5. **Singular retained pair.** Append a decoupled retained zero pair.
   Check its vanishing vacuum Pfaffian, and compare the saturated
   retained two-source coefficient through a direct bordered Pfaffian
   and an independent Grassmann coefficient at the exact point. Its
   integrated coefficient is `-5051/2`, whereas the normalized fine
   Pfaffian mean is `5051/2`. No retained inverse is used.

## What is saved in full

`complete_source_polynomials.json` contains all 2048 polynomial source
coefficients, all 2048 mass jets and all six auxiliary readout
polynomials. `complete_two_source_haar_tensor.json` contains all source
labels, the complete 66 by 35 coefficient array, the entire 35 by 35
moment matrix and the complete 66 by 66 Haar tensor.

`structured_haar_certificate.json` binds their hashes, the core
implementation hash, the full six by six auxiliary table, contraction
counts, signed cancellation totals, source contacts and singular-pair
result. `source_manifest.json` binds four immutable PR #228 inputs to
their Git blobs and SHA-256 values.

## Limits

All exact arithmetic here has zero rounding error. The fixture uses
one Haar link and two fixed spatial links. Its complete boundary source
rows are auxiliary data rather than a globally embedded original
thermal configuration. Neither the original physical thirteen Haar
bilinears nor the original physical signed centers are evaluated by
these checks. The original determinant exclusion, required integrated
bracket or small-ratio sequence along `beta_N=4 log N` remains open.

The recorded reuse applies after the complete source polynomials have
been formed. It excludes their construction cost and integer bit
complexity, and makes no total speedup claim over direct Ward.
