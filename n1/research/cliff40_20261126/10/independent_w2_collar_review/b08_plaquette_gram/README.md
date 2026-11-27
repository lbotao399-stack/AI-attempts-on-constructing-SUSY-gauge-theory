# Exact-field local plaquette Gram lower bounds: no Wilson factorization

Use the two actual #53 f64 fixed fields from ../b08_native_fixed_field_witness.md;
a same-seed but different archive step is not interchangeable. Export their
raw bytes with that independently checked reader before running
`python3 -I -B certify_gram.py PATH_TO_EXPORTED_FIELDS` (NumPy). Directed
binary64 arithmetic evaluates every 3x3 Gram and Sylvester shift, pinning
the exact binary64 dyadics in the original fields. The floating 3x3 eigenvalue
is explicitly descriptive only; the strict Sylvester enclosure is the proof.

For each positively oriented elementary plaquette p and each of its four
vertices x, let R_{p,x} be the adjoint cyclic holonomy at x. Temporal AP signs
cancel on the plaquette; individual edge differences include the AP transport.
Telescoping the four transported edge differences and Cauchy–Schwarz give
|| (I−R_{p,x}) ψ(x)||² at most four times the total squared difference on p.
Summing over all oriented planes and roots on this periodic N=6 grid, each
physical undirected link occurs in 2(d−1) plaquettes per d included directions
and four roots per plaquette. Consequently
`Re D_W(0) >= t/[64(d−1)]` when every local Gram
`Σ_{p rooted at x}(I−R_{p,x})* (I−R_{p,x})` has floor t. The remaining
direction in the spatial-only case contributes a nonnegative form. Spin is
spectator in this comparison. The quaternion formula is
`(I−Ad q)^*(I−Ad q)=4(|v|²I−vv^T)/|q|²` for q=(a,v), scale-invariant
under exact per-link normalization. The interval test checks all three leading
principal minors strictly positive for every shifted 3x3 Gram.

All-directions lower bounds: seed 810019 2113/98304; seed 810011 643/32768.
The same-field brackets use m=−21/1000 and m=−19/1000 as strict positive
endpoints, respectively; negative endpoints remain −3/4 and −7/8, from
the archived inertia, not a new solve. Spatial-only bounds 129/16384 and
1447/131072 also exceed 1/2592. Since adding complex m changes Re D by Re m,
the original fixed-field Wilson determinant and charge Pf cannot vanish in
Re m > −floor (the normalized even-Schur scaling is nonsingular there too).
This excludes a fixed-field crossing in the admitted lifted mass window on
these two fields; it gives no general ensemble law, numerator zero bound,
corank-two result, or physical sign. No official milestone is advanced.
