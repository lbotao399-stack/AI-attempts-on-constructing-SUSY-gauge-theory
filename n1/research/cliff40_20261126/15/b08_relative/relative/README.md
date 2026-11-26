# Relative complete Gaussian response

26 November 2026. Scientific base:
`96ed5dd0ef900f1f511f68ef41460427bc97c39f`.

The [proof](relative_gaussian_ward_response.md) establishes complete
identity-reference Gaussian integration at the existing retained
radius two and its first two real mass responses:

\[
\|\mathcal G_m\|\le1,\qquad
\|\partial_m\mathcal G_m\|\le9/8,\qquad
\|\partial_m^2\mathcal G_m\|\le201/32.
\]

The constants are independent of volume and remain unchanged for any
finite number of independent copies. The exact two-copy readout of
each original current determinant has norm at most \(\rho^{-4}\).
Consequently full source-factor errors and their complete mass/coupling
marks transfer to the original determinant without a reference-vacuum
volume loss. Every retained mode, original source and contact remains.
The original fixed-bare condition and the separate fixed-output variant
are distinguished explicitly.

There is also an actual finite-volume conditional theorem for the
**already admitted PR173 canonical source family**. At its identity
coarse center and frozen real reference, if \(bV_c/2<\log2\), the complete
source-normalized series differs from one by at most
\(e^{bV_c/2}-1\), on the same admitted joint mass/coarse/source domain.
Curvature-dependent Ward tags require their own connected source-map
admission before that specialization applies to them.

The exact verifier and [certificate](relative_gaussian_response_certificate.json)
contain 28,892 checks and nine source identities: eight immutable Git
blobs and the frozen same-packet thermal Gram theorem. Run:

```sh
python verify_relative_gaussian_response.py --check
```

The new results do not establish the interacting source-factor error
at the original Ward signal scale, its marked residual, the full coarse
integral, a physical determinant margin or B08. The common physical
partition cancels from the mass ratio; no separate quantitative
partition lower-bound gate is added. The proof states the exact
remaining assumptions and the restriction to the identity reference.

The `reviews/ward_replay/` directory is an isolated temporary replay
of another component and is excluded from publication. Its separate
review and small receipt may be moved into that component's review
directory without changing their bytes.
