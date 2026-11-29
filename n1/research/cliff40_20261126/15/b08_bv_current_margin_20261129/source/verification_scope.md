# Verification scope for the complete original current blocks

The scientific input is PR 229 at
`de25a119e610177b1b97456b57e6f7380c62cc61`. The five frozen inputs have
their repository Git blob identifiers, local SHA-256 values and exact
byte lengths in `source_provenance.json`.

Run the verifier from any directory:

```sh
python -I -B bv_current_margin_20261129/source/verify_complete_current_blocks.py
```

Default replay is read-only and compares all executed results and the
proof/verifier/input-manifest hashes with
`complete_current_blocks_certificate.json`. `--write-certificate` is
explicit authoring mode.

The seven check groups are:

1. Frozen PR 229 input identity and all input bytes.
2. The four actual ordered clover paths, their geometric anchors and
   their common orientation, including periodic seams.
3. Every original sink leaf description at periods 36 and 39, separately
   for both original readouts' common `c`, `tau` and `s` geometry.
4. Every entry of the complete geometric intersection-count matrix.
5. Genuine periodic plaquette boundaries, their uniqueness and the
   probe/sink separation needed for exact Haar orthogonality.
6. Formal coefficient identities for the center-weight pairing and
   correlated squared error, using actual original plaquette boundaries.
7. The unchanged center charge of the mass contacts and the explicitly
   shifted boundary charge of the original gauge-force contacts.

The count of internal assertions in the JSON records the implementation
work; it is not a count of additional scientific theorems. The
finite-center algebra keeps all source and weight coefficients formal.
It does not substitute an assigned-holonomy clover fixture or claim an
evaluated physical Pfaffian.

The all-period statements are established analytically in
`complete_current_center_blocks.md`. The original-period enumeration
tests their combinatorics. No actual source Haar integral, signed
physical current center, determinant margin or tuned mass is evaluated.
The result requests zero new completion credit and leaves the reviewed
40.44 and the scoring ledger unchanged.
