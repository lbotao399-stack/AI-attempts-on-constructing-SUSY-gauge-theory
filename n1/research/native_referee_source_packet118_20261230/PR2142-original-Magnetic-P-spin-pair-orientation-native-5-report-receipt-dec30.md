# Original Magnetic P literal spin/pair orientation native 5-report receipt

Exact source under t06-uv20/quarter2133:
- OriginalMagneticSign.lean SHA256 ab5a2d6cd2d5785005f42488d6ee7116a754ae53f6735f01e3ad3bebe4dd2f47
- original-magnetic-sign-replay.log SHA256 d056f62db4f61b2dda1a82535f98b424672b84b741fa824bec380a4dab327353
- OriginalMagneticSign.olean SHA256 4566c7277a53aa270ae706388ec9cf50b0baeefb949b8b5115b0efe26d409cb5
Exact pinned shared Lean4.32/Mathlib, LEAN_NUM_THREADS=1, -DwarningAsError=true --trust=0, timeout120, EXIT0. No warnings or extra axioms. Reports:
OriginalQuarter.original_magnetic_spinJ_antilinear
OriginalQuarter.original_magnetic_charge_identities
OriginalQuarter.magnetic_site_matching_sign
OriginalQuarter.magnetic_site_unique_matching
(all [propext, Classical.choice, Quot.sound]),
OriginalQuarter.magnetic_site_pairs_cover ([propext]).
Uses literal original U01 gammaSpin, gradingSpin, spinJ and C=-JΓ in GaussianInt. Proves all four spin antiunitary row identities, C real skew and J²=-1/J grading commute, unique sparse 12-slot site matching with six inversions and product -1 plus injectivity. Thus exact finite orientation ingredients for mathematical Pf(C_site)=-1 and even n Geometry Pf(C)=+1. The actual mathematical P sign proof 20:38:53 and true fixed-ratio same-law TwistedPair 20:40:32 independently B7 narrow accepted. This source does not itself prove full Pf block product, physical overlap analytic sign, terminal missing-column estimates or whole leaf; no 4.19 replay or score claimed.
Additional terminal compression arithmetic native PASS3 (8 total): same directory OriginalMagneticPairTrace.lean SHA256 e915bd150766ff6be7a78c1f6d7744d960616af537ea503023ed650d1055428e, original-magnetic-pairtrace-replay.log SHA256 2743df9d1bf255fe574c5f64e1c65b044bf2cb9110b4aef085cd2bc22322ab8b, object 0fab90b9ce517b3d7ed4512b112ac1d5aaf7144dcc2f1a8b444572d68d8b1164. Exact pinned Lean4.32 warningAsError trust0 EXIT0. magnetic_pairtrace_formula, magnetic_pairtrace_lower, magnetic_one_line_trace_zero all [propext, Classical.choice, Quot.sound]. Paired eigenframe of H_f with two quaternionic lines and arbitrary second compression's four diagonal entries: exact normalized trace expression ≥2 λf λg, and one-line exact zero. No simultaneous diagonalization or formal analytic frame asserted.
