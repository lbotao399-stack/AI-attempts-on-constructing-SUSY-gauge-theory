# Literal overlap/clover spin1 gauge-arm weak2 sign: reproducibility package

Signed /root/np_coefficient_rg, Dec27 UTC. This package certifies a **conventional bare one-loop matching coefficient**, not the native same-history quantum spin1 arm a_N or the separate physical anomaly v. No score change.

## Certified result

SU(2) adjoint raw connection U=exp(g_C A^aT^a), T_a=−iσ_a/2, canonical bare Feynman covariance δ_abδ_μν/hat k² in this raw connection convention; literal overlap D=(1+Γ sign H)/2 and literal four-plaquette clover variation. Strip the common gauge-arm scalar, choose native qV_μ=−γ_μ X. Project spin1 of K with −ε^{ab}/4 using inverse-upper dotted raising and the independent external root momentum derivative in U_{++}; explicit U comparator in the same centered doubled amputation reads +1 for each axis, with q nonzero and independent. The exact doubled Weyl-EOM comparator is null in this root-leg derivative by slot deletion/chirality; subtraction improves IR, not an arbitrary finite change of the U coordinate. The weak2 coefficient multiplying g_C² is positive:
```
R = integral of U_avg − S_ir in [0.025494608612832485, 0.025840768052037964]
S_ir integral in [−0.02503676075090146, −0.025036566845558907]
a_lat = R + S_ir in [0.00045784786193102384, 0.0008042012064790571]
```
Numerical IR-subtracted central estimate about 0.0006315; only the displayed interval is rigorous. No division by the full physical KJ anomaly coefficient is justified without actual common source transfer/normalization. Main signed proof: E12-2-K-to-U-bare-weak2-positive-certified-dec27.md; detailed operator/master, soft and source-matching limitations: E12-2-K-to-U-axial-EOM-null-and-weak2-target-dec27.md.

## Run order

Place all listed files side by side with their exact basenames, no external runtime paths. Python 3, NumPy, SymPy (QQ(i)) required; SciPy only for optional noncertificate numerical Z0 in the analytic DAG script. Recommended single-thread BLAS for deterministic numerical comparisons.

1. Native U phase, literal gauge tangent and ordinary finite quadrature checks:
```sh
OPENBLAS_NUM_THREADS=1 python check_E12_K_to_U_native_root_leg_normalization_dec27.py
OPENBLAS_NUM_THREADS=1 python check_E12_K_to_U_bare_one_loop_master_dec27.py 4 0.02 3 2
OPENBLAS_NUM_THREADS=1 python check_E12_K_to_U_bare_reduced_quadrature_dec27.py 12 0.0001
```
Arguments to master are N, external delta, p axis (zero-based), independent q axis; default run is a longer grid sweep. The normalization script imports the master by basename. Reduced quadrature optional, may take several minutes. Noncertificate numbers only.

2. Analytic root-momentum derivative DAG and numerical grid values (optional):
```sh
OPENBLAS_NUM_THREADS=1 python check_E12_K_to_U_bare_analytic_DAG_dec27.py 32
```
Expected analytic derivative .0006197109493 on this midpoint grid, exact-residue-corrected .0006316862507. Grid value is not the proof of positivity.

3. Exact QQ(i) infrared residue and full scalar reduction:
```sh
OPENBLAS_NUM_THREADS=1 python check_E12_K_to_U_soft_residue_exact_dec27.py
OPENBLAS_NUM_THREADS=1 python check_E12_K_to_U_bare_exact_scalar_reduction_dec27.py
```
Soft directional/orbit exact checks: signed orbit of one, two, three equal nonzero components averages 0, −5/36, −5/27. They fix (5/18)(Σ n_i^4−1) by signed invariance and angular degree≤6. Full exact Laurent expansion takes substantial time (~8–12 minutes in the run): 60,829 terms → 9,638 symmetric cosine terms → 1,074 elementary terms → raw numerator69 terms → normalized IR-subtracted angular75 terms; final table exact equality assertion.

Faster independent algebra replay if the saved exact intermediate polynomial is accepted:
```sh
python check_E12_K_to_U_cos_poly_replay_dec27.py E12_K_to_U_exact_sym_cos_poly_dec27.json.gz.b64
```
This verifies compressed gzip-decoded SHA256 `852facbd9bcbddab3a23b337ae074036751eff17ab696bbbd0a4ee0c81464be2` and recomputes the elementary reduction/IR cancellation exactly. It is not a replay of the earlier DAG→Laurent conversion, which step 3 supplies. The exact angular table is embedded in the interval script and also separately supplied as text.

4. Strict outward subtraction constant and final rigour:
```sh
OPENBLAS_NUM_THREADS=1 python check_E12_K_to_U_Z0_outward_directed_dec27.py
OPENBLAS_NUM_THREADS=1 python check_E12_K_to_U_bare_positive_interval_dec27.py 32
```
Z0 directed output [0.1549329853774398,0.15493438149590594]. Final N32 52,360 sorted orbit cells output exactly the R,S,a_lat enclosures above in the reference run, exit0 PASS lower>0. Uses rigorous Taylor trig endpoint intervals, exact normalized angular box, outward interval pure fourth derivative jets and tensor Gauss error h^4/270 per coordinate, direct safe range at origin, exact orbit multiplicity weights, directed sequential endpoint sums. No SciPy/library Bessel value or finite-grid extrapolation in either sign certificate.

## SHA256 of exact UTF-8 file contents

These hashes are for the exact source/data contents as exported, with their recorded trailing newlines (do not silently add or remove a newline from data files). All paths inside the package are portable basenames.

| Basename | Bytes | SHA256 |
|---|---:|---|
| check_E12_K_to_U_bare_one_loop_master_dec27.py | 8718 | `d78e96e34bea69c5d0b1ee07b13f3ece45a1976063589dc092bcdc67664c0c95` |
| check_E12_K_to_U_bare_reduced_quadrature_dec27.py | 9668 | `dbc65fb7a17f4dcf7eca8527a82467e9a304b3ebab346e1bc9607e40d12171c1` |
| check_E12_K_to_U_bare_analytic_DAG_dec27.py | 13599 | `4ae9726d51a701f63d4e7743c88abdb3feb8257fdbbe3d47ce94a9d88018e6ed` |
| check_E12_K_to_U_soft_residue_exact_dec27.py | 12848 | `8f45c4e9b618cd457eea24ebcb4ff72ea36614b2f4c2c219c428c4d0524ea432` |
| check_E12_K_to_U_bare_exact_scalar_reduction_dec27.py | 22275 | `13f0a74c036a1ee297d72a911a4ad309eada50f4997b8668dbbf42a29cc26a52` |
| E12_K_to_U_exact_sym_cos_poly_dec27.json.gz.b64 | 48800 | `7e197e5e013a6cb0142ea23b4e0406903be53aabe66b4fcffd63f3bd4c02b36e` |
| check_E12_K_to_U_cos_poly_replay_dec27.py | 6568 | `88f65df5d1e89f4d5783c3e5929523a07b35e3f92a64c032612e3a8180f55a44` |
| E12_K_to_U_IR_subtracted_angular_terms_dec27.txt | 2840 | `81203e4dcd70685e03426bab89d713c5c38f5164e457e7d01182a636207e378e` |
| check_E12_K_to_U_Z0_outward_directed_dec27.py | 3133 | `2d9643b3c6b43234c6e2f8c95dfa8a9f7ca28308cfc6ca653caeeacae48555e7` |
| check_E12_K_to_U_bare_positive_interval_dec27.py | 10691 | `a0d5714108dd21e1d025280aefe915c5a74e3ceeb7efd3a63ee501ffdaa8ab51` |
| check_E12_K_to_U_native_root_leg_normalization_dec27.py | 1049 | `b309a5dc7f054a9da2b1f184fb8a04374e061d77716d2f6bd650bcd821ccf317` |

## Scope

Ordinary bare local weak2 coefficient with the literal regulator and explicitly declared gauge/coupling/spin phase convention. Exact EOM comparison, operator/projector signs, independent p,q first jet, conventional Wick/master and IR subtraction are part of the evidence. The root-leg amputated coefficient is not the original stationary source array after a changing-ratio fitted history. Actual weak2 same-history hard-window projection and the separately prescribed G;K contact c_N must still be matched, with common source normalization or a_N/(a_N+c_N) comparison. No native a/c fraction, no nonperturbative flat correction, no full E12 completion is claimed.