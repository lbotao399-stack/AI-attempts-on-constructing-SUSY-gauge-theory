# Replay: original literal QO direct/contact strict continuum split
Research-only. Original actual AP Common/model and fixed source scope in np-QO-direct-literal-gauge-contact-strict-continuum-split-dec27.md; no score. All files below ordinary standalone Python scripts or JSON, no private runtime paths; optional heavy exact symbolic/radial checks take several minutes.

## Reproduce exact scalar and interval
1. Run check_np_QO_direct_SD_exact_factored_Kronecker_scalar_dec27.py with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1. Requires Python3, NumPy, SymPy and system libgmp (ctypes). Exact denominator factor map 8 inverse nodes. Only real sign-even parity mask0 survives; common circuit denominator W9 T6 B4 A4, numerator 299470 live polynomial nodes. Uses exact GMP signed integers with structural coefficient L1/digit bounds and 20 integer interpolation points; all Newton coefficient denominators assert1. Expected 20873/18039 numerator monomials, 38912 total, 1162 elementary monomials, final NORMALIZED_TABLE [6,4,4,4], 656 terms. Numeric arbitrary sign average replay error <1e-15. The supplied JSON np-QO-direct-SD-normalized-exact-656-table-dec27.json is this exact table.
2. Run check_np_QO_direct_SD_exact_residual_subtraction_dec27.py. Exact subtract S/A, S=1/10−67b/60+16b²/5−9c/5, using supplied exact normalized table baked into script; output RESIDUAL_TERMS808, all A exponents≥0, W exponent−6,Q exponent−4,T exponent+b exponent−4. Supplied np-QO-direct-SD-regular-exact-808-table-dec27.json exact output. Independent 945 exact rational five-tuple replay F−S/A−R=0.
3. Run check_np_QO_direct_SD_singular_scalar_c_interval_dec27.py. Uses prior independently certified Z0=[.1549329853774398,.15493438149590594] from #1060 exact Bessel interval. Expected N32 I_c [.004574348774880753,.004741859254584561], I_S [.0009103694740830985,.001010904847706767]. Exact punctured IBP proof and origin cube bound in final note §2/main §11.
4. Run check_np_QO_direct_SD_interval_angular_waterfill_Wdirect_dec27.py (table baked into script). Requires Python3, NumPy, ordinary directed IEEE float nextafter. N16, rounds2 cap3000, stop after round1. Expected:
   ADAPTIVE0 boxes3876 residual [-.012659028294126507,.01790949060728353] (mid .0028219437436072304).
   ADAPTIVE1 boxes20147 residual [.002278528232479597,.003365525553596534], total outward [.003188897706562695,.004376430401303302].
   FINAL same residual. Do not use nondirected stop predicate as evidence; printed OUTWARD total is strict.
   Direct fraction 8π² d [.2517852707145192,.3455490939981149], prescribed complement [.6544509060018849,.7482147292854809].
5. Independent fallback check_np_QO_direct_SD_interval_angular_waterfill_dec27.py (without direct W Taylor intersection) N16 adaptive1 20145 boxes, residual [.0006774875029649304,.004966657250421791], total [.0015878569770480285,.005977562098128559]. Independently 945 full replay identical. Both certify 0<d<1/(8π²).

## Source and origin independent checks
- check_np_QO_direct_tree_spin_projection_exact_dec27.py (exact192 tree Clifford projection).
- check_np_QO_direct_SD_constant_Ward_dec27.py (12 constant Cartan-link gauge covariance numeric derivative fixtures max1.8e−11).
- check_np_QO_direct_SD_analytic_numeric_dec27.py (analytic independent external Taylor finite N2/4).
- check_np_QO_direct_SD_mixed_jet_DAG_dec27.py (original exact QQ(i) DAG, N2..16).
- check_np_QO_direct_SD_alternate_H2_divided_difference_dec27.py (independent overlap H² inverse-root Taylor, N2/4 all5 cycle agreement3e−18).
- check_np_QO_direct_SD_finite_midpoint_outward_interval_dec27.py (strict finite midpoint N2/4/8 only, not continuum; exact rational Machin π bracket).
- check_np_QO_direct_SD_exact_radial_singularity_dec27.py, check_np_QO_direct_SD_exact_radial_regular_higher_dec27.py (independent exact origin Laurent cancellation and angular residual coefficients).
- check_np_QO_direct_SD_radial_complex_majorant_dec27.py (exact complex radial absolute majorant of d itself, bound110378728939, no extra /4).
- Independent 945 residual/adaptive/waterfill and Wdirect audit, independent 947 physical normalization source-scope acceptance; final theorem note contains exact actual/Common scope. No separate rotated pure continuum input or full original Ward gate.
