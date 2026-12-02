# Independent review of the canonical connection and spatial current estimates

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/halo_signed_comparison`. This is distinct internal mathematical and source-scope review, not external or formal-proof-assistant certification.

## Reviewed snapshots

| Artifact | SHA-256 |
|---|---|
| `halo-transport-next/canonical_electric_metric_connection.md` | `a11eede503f217134280cb098467f3114e7908c95c2b4d84703018e7621a49f1` |
| `halo-transport-next/verify_canonical_electric_connection.py` | `138bb2527f7952bb7dafe394d54dbdd30a20ba04a306a4ca609b28683c201f22` |
| `halo-geometry-next/current_spatial_halo.md` | `6b10dc21894fee0501d49fe12d1582b9e43b0bfc887f2d8c299dfc28cb722418` |
| `halo-geometry-next/temporal_cut_comparison.md` | `725bdeabaca4e09583f0d02a068a6d9dd74b3dfa8deba8a5106e43abdc9dfc62` |

The reviewer authored the separate complete-source reconstruction and its smooth-repair long-arc diagnostic. The reviewer did not author the canonical connection theorem or the spatial current theorem. The coordinating `/root` authored the smooth 900-weight repair used elsewhere; this review does not present that coordinated contribution as independent authorship.

## 1. Canonical factor and both source orders

The factorization `F=LL^dagger` and the complete exterior-power derivative give the three terms in equation (2): scalar trace, number operator, and annihilation pairing. The number coefficient solves the Sylvester equation

\[
B_m^{1/2}\left[B_m^{1/2}(DB_m^{-1/2})\right]
 +\left[B_m^{1/2}(DB_m^{-1/2})\right]B_m^{1/2}
=-(DB_m)B_m^{-1/2}.
\]

Its integral solution is equation (3), without a commutation assumption on the tangent. The original creator and annihilator orders in equation (6) follow separately from the differential product rule. Differentiating the balancing halves is necessary; it gives exactly the anti-Hermitian connection. A real scalar Wilson-density score cancels from that connection. The original cubic contribution remains in the row-times-quadratic product.

The initial draft omitted a plus sign between the first and second terms of equation (2). The author corrected this typesetting error before the reviewed hash was frozen. The corrected displayed formula agrees with the exact verifier.

## 2. Connection norm eight and curvature 288

The trace of the number coefficient is real. Therefore its anti-Hermitian part has trace zero. The norm of its complete number operator equals one half of the trace norm of that anti-Hermitian coefficient, because all occupation subset sums occur and the sum of all one-particle eigenvalues is zero. Combining this with equation (4) costs `||DB_m||_1/[4(1+m)]`.

For the pairing part, one complete two-mode block with pairing singular value `s` has anti-Hermitian eigenvalues `0,0,is/2,-is/2`. Its operator norm is one quarter of the trace norm of the full antisymmetric pairing matrix. Every block and occupation is present. This costs `||DA_can||_1/[4(1+m)]`. The inherited two-incident budgets are eight for each trace norm, so the total is exactly bounded by `4/(1+m)`, and by eight at `m=-1/2`.

For `S=L^(-1)dL`, separate its Hermitian and anti-Hermitian parts in the full Maurer--Cartan equation. The anti-Hermitian part gives

\[
d\left(\frac{S-S^\dagger}{2}\right)
 +\frac{S-S^\dagger}{2}\wedge\frac{S-S^\dagger}{2}
=-\frac14(S+S^\dagger)\wedge(S+S^\dagger).
\]

This is exactly equation (12), including the noncommuting Haar-vector-field bracket. Its norm is at most one half of the product of the two complete balanced-score bounds. The inherited two-incident score bound `12/(1+m)` gives `72/(1+m)^2`, hence 288 at the endpoint. The individual-bond bound is 72. Unitary path transport and the stated rectangle-area estimate follow with the specified commuting-generator hypothesis. They do not imply that a global flat connection exists.

## 3. Weighted trace bounds sixteen and thirty-two

The graph-distance multiplier changes each of the six nearest-neighbor spatial hopping coefficients by at most `1/12`. Their coefficients have magnitude one half. The row and column sums therefore bound the conjugation error by `3/12=1/4`, leaving real part at least `I/4`.

For an accretive matrix with real part at least `I/4`, the resolvent integral gives inverse-square-root norm at most two. In the square-root integral, `Re(B+sI)^(-1)<=I/(s+1/4)` implies that the square root has real part at least `I/2`. Its semigroup norm is consequently at most `exp(-s/2)`.

Putting the graph weight on both sides of the localized derivative coefficient is legitimate: the weight equals one on the whole support of each differentiated bond, while the two neighboring propagators use opposite similarity conjugations. Equation (3) then integrates `2 exp(-s)` and gives `2||DB_m||_1<=16`. The two inverse-square-root factors surrounding the pairing derivative give `4||DA_can||_1<=32`. Taking the anti-Hermitian number coefficient preserves that trace-norm budget. These bounds are for one original spatial slice; they do not control a temporal field row or move a current insertion between cuts.

## 4. Inherited results and the full sixteen-state diagnostic

The reviewer independently fetched and read these immutable inputs at `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`:

- `current/sources/concurrent_complete_fermion_connection_bound.md`, blob `b7e7c968cc452a532f16d1cd9d17a63f1cb0ea88`;
- `b08_running_domain/response/polynomial_full_current_response.md`, blob `30eacc3a0a63b289689f6081e673376358205ea8`.

They already prove the complete normalized electric identity, scalar cancellation, positive-square-root connection control, coherent orders, and the `8,8` derivative budgets with balanced score `12/(1+m)`. The new note attributes those facts correctly and claims its sharper canonical-factor bound, curvature, and coefficient localization separately.

The reviewer also read the full inherited `gaussian_slice_source_comparison_obstruction.md`, blob `84c8dec1894e5f23b62966f5cb748b2b6e257329`, at PR292 head `2c176c5f0366f673052eabea30a6cc0397d39f59`. Its sixteen states are two bosonic values times all eight three-mode Fock states. The connection in equation (17) commutes with its first elementary row, while the Hermitian density score produces the nonzero complete cubic mark (18). This does not defeat or remove the inherited two-arc counterexample. The author explicitly distinguishes the local eight-state algebra replay from that published sixteen-state thermal proof.

## 5. Spatial current normalization and exact count

The original source-plane theorem supplies the positive current form with precisely `N^3 Z_N <Phi,Phi>_t` as its denominator. Its spatial translation and proper cubic symmetry apply after summing all four output rows, also for a complex electric/magnetic source direction. No current-plane condition number is inserted.

For a fixed spatial plaquette orientation, the exact radius-count generating function is `4(1+z)/(1-z)^4`. Its radius-six coefficient is

\[
4\left[\binom93+\binom83\right]=560.
\]

All three orientations therefore give 1680. The full SU(2) identity `4(1-q^2)<=8(1-q)` then gives exactly 13440 for the chord-square sum and `12096000(1-1/sqrt(3))` for its smooth-repair multiple. The bad-plaquette factor is exactly `8*120^2=115200`.

The enlarged count is `4r^3+90r^2+674r+1680`. Summation over the complete integer distance distribution gives the rational geometric-moment formula in equation (11), with no logarithmic radius choice. It applies to a complete matrix multiplier at that same cut with the stated pointwise operator norm. It does not apply automatically to the underlying Majorana row repair.

## 6. Recentring the cut

The two columns in equation (3) of `temporal_cut_comparison.md` reproduce its moved insertion by Hilbert--Schmidt pairing and cyclicity; their exponents each sum to `N-4`. Cauchy--Schwarz therefore introduces exactly the ratio in equation (4), without a spurious shortened-period normalization.

The shifted interpolation budget in equations (5)-(6) retains the smaller of the two original arc lengths. Convexity of the complete spectral sum makes the ratio at least one, and its logarithmic second derivative is four times the variance of the difference of the two logarithmic transfer energies. The symmetric two-state test has the stated inverse-source bounds and yields the factor at least `exp(kN^3)/3`. It is a diagnostic of the abstract premises, not an original Wilson counterexample. Thus no uniform recentering estimate has been inferred from first moments alone.

## 7. Actual independent replay and conclusion

Executed successfully:

```text
python -I -B halo-transport-next/verify_canonical_electric_connection.py
PASS: 53 exact full-Fock identities; all eight states, every elementary row and both source orders retained.

python -I -B halo-geometry-next/verify_current_spatial_halo.py 
  --source-cache halo-geometry-next/sources
  --output halo-signed-next/independent_spatial_replay.json
```

The spatial replay required and rehashed all five supplied source-cache files, checked their immutable Git blobs and SHA-256 values, enumerated the periodic radius-six count 1680, and verified the exact geometric numerator `[1680,-4272,3708,-1092]` and every displayed rational constant. The saved receipt contains the actual command and reviewed proof hashes.

No unresolved mathematical error was found in the reviewed final snapshots. The paid results are the complete canonical connection bounds and the spatial multiplier bounds in the actual current norm. Their composition into a bounded multiplier at the required physical cut is still unproved. The full signed Ward endpoint, source-relative four-dimensional repair, and B08.3.3 score increase do not follow from this review.
