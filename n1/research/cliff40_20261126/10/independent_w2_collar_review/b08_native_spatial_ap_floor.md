# Real beta8 archived field: rational AP margin at m=-897/50000

Use the **same** seed 810019, step-zero 165888-byte little-endian f64 archive field as
the earlier fixed-field witness. The archived negative endpoint stays m=-3/4; no
negative factorization was rerun. Proof requires no simulation or spectral solve.

For spatial line x, let k_x be the exact normalized temporal quaternion scalar
squared. The smallest temporal AP half-Laplacian eigenvalue is
1-cos(arcsin(sqrt(k_x))/3): the adjoint holonomy phases are 0 and ±2φ with
cos²φ=k_x, and the length-six temporal twist includes the AP phase π.
Since (1-y²)^(-1/2)≥1+y²/2 for 0≤y<1, arcsin(a)≥a+a³/6. Using the
alternating cosine bound on [0,π/6] and monotonicity of s/2−s²/24 there
gives a rational temporal lower potential v_x, obtained by rounding
u/2−u²/24 down to the 2^-32 grid, where u=k_x(1+k_x/6)²/9.

Group all time, spin and color into the fiber at x and write f_x for the
fiber norm. Spatial links are unitary on each fiber. Reverse triangle
bounds each spatial half-edge quadratic form below by (f_x−f_y)²/2
(one term per undirected bond). Thus Re D_W(0) bounds the quadratic form
of the scalar operator K=half the periodic 6³ graph Laplacian + diag(v).
Its diagonal is 3+v_x and each of six distinct nearest neighbors has
off-diagonal entry -1/2. For a positive integer vector h,
diag(h)^(-1)K diag(h) has the same real eigenvalues as K. Its Gershgorin left
endpoints are 3+v_x−Σ_{y~x}h_y/(2h_x), so their minimum rigorously
bounds the bottom. A floating proposal is optional; the frozen integer
witness and all entries used in verification are checked in exact arithmetic.

The checked lower bound is 10296094616215969/573620254207377408
(≈0.01794932194). Therefore at -897/50000 the direct real-part gap
is at least 16710174173807189/1792563294398054400000 (>0).
Accretivity persists up the real mass ray and fixes the original Pfaffian
orientation to positive. Combined with the earlier same-field negative
archive evidence, at least one vacuum Pfaffian zero lies in
(-3/4,-897/50000). This is **not** uniqueness, corank 2, native marked-source
measurement, or an ensemble critical Ward bracket.

Replay using the first witness's archive reader with --output-dir to export its
810019.f64, and compare the following stdout byte for byte:
`python3 -I -B b08_native_spatial_ap_floor.py 810019.f64 b08_native_spatial_ap_floor.json`.
The proof combines the spatial-fiber comparison from the independent workline
(which itself certifies -3/200 by a constant-vector Temple bound) with a
sharper rational angular bound and a nonconstant diagonal similarity.
