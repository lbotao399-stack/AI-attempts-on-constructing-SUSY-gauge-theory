# Actual macro x/r chart: continuous full bare-mass target

Identical genuine physical support and normalization as
GLOBAL_X_R: native N6 beta8 AP, x entire SU2, r entire SU2 cap
chord .002, actual p axial radial, true Q outside chord .001,
exact fixed w=positive color3 Cayley 2.5e-7 and other exterior
fixed. There is no inference for arbitrary p direction, the
remaining ambient exterior, any mass outside the certified
window, or the continuum limit.

Native interval engine: original Q→r reverse Schur, with same actual
map from the literal AP Fourier and source rows, implemented with
C-backed Arb complex balls (192-bit midpoint, directed). The input
mpmath dyadic enclosure endpoints are exactly represented and
re-enclosed in Arb with outward radius. Full+cap quiet nodes
evaluated independently. All 72 original Q nodes of a real m0
held-out native r/Q chart and all four N,D,capN,capD overlap
the forward native directed receipt. No float fit, regularized
determinants, ignored imaginary components, or synthetic mass.
only within an isolated runtime dependency python-flint 0.9.0;
the repository and global Python environment were not modified.

Each genuinely massive evaluation reruns the literal finite AP
Fourier kernel at its signed bare mass, evaluates all 34 actual
x bases, each of 34 actual r bases and 72 coupled Q atoms,
83,232 directed atoms per mass. Actual raw G, source and Pf
correlations are retained. Independently exact nested degree-5
directional/radial x/r cubature uses the affine normalized
fourth-angular correction as in the original m0 certificate and
compares D/capD constants. For the physical p-even reduction only
the final orbit is interpreted as p integrated. The exact
normalized raw function F(m) is relative to actual free Pf(m).

Actual nodes m=-1e-8, 0, +1e-8, +2e-8 (m0 reuses the earlier
native signed receipt). As a separate intermediate result, the
positive measured secant at h=+1e-8 is about -1.4577310294e-15
(signed; mass not even). Exact |F''|<.001234236 via the original
physical p-pair mixed derivative proves continuous |m|<=1e-7,
raw >2.6858095662e-17, repaired ratio >2.5355005352e-13.

Full-target proof:
* Complex disk |m|<=.25 of the normalized raw function is controlled
  by the true finite AP resolvent. The free bound is 2/(1-2|m|);
  actual x/Q endpoint restriction <.31+|m|*.118/(1-2|m|).
  Strong x/Q disjoint max operator defect <=2 on all true SU2,
  followed by weak p/r/w max .004002. Both Woodbury denominators
  nonzero on disk and the finite relative Pf branch is holomorphic.
  Exact same real directed endpoint methods hold at complex z;
  at adjoints use Wilson gamma5-Hermiticity between z and conjugate
  z and take the common disk norm.
* For the absolute holomorphic bound use the actual positive x/Q
  radial cubature nodes, all a>.854 so strong defect <1.06, valid
  everywhere on disk. The positive normalized cubature equals
  the native analytic function on the real axis and either directly
  or by the identity theorem gives the holomorphic extension.
  Exact p paired physical symmetry: F_even in p orientation (NOT
  mass), so bound difference of the two p Pf/source terms using a
  Dirac t interpolation between physical p endpoints. Its rank8
  slope <=2 sin(theta_p), its root source is proportional to sin
  theta_p, and exact E[sin^2(theta_p)] bounds the t derivative.
  Both complete quiet and removed quiet cap appear in |F(z)|
  bound, with factor 1+native cap fraction. This gives
  M<.000174593 for |F(z)| on .25. No guessed mass parity or
  phenomenological extrapolation.
* Exact rational/dyadic signed cubic and independent Newton
  calculation on actual h-spaced nodes. For T=1/41472, Cauchy
  |F^(4)|/4!<=M/(.25-T)^4, with actual signed four-node
  interpolation error at most M((T+2h)/(.25-T))^4.
  Actual normalized signed D log derivative bound recomputed
  on the entire real target, relative to same actual free Pf(m).

Final full-target result PASS. Three real nonzero passes consume
249,696 fresh native directed atoms. The independent original mpmath
forward r→Q cold replay also passes at genuine m=+1e-8: all
72 full+cap quiet nodes, all N,D,capN,capD overlap the corresponding
Arb reversed row with correct x middle and r cube ports.
Runtime about 1.25–1.35s/actual x base on one thread; no GPU.
Actual three degree contributions over the entire target are
3.51497654895e-20, 2.61479288938e-24, 1.04727082104e-28;
the independent exact fourth remainder is 1.51654106717e-20.
For each real |m|<=1/41472,
  3.359621839915986e-17 < original common raw N
    < 3.369685398127748e-17,
  .9314440034398193 < actual original D < 1.0421485625132473,
  3.171198543857652e-13 < original fixed-w repaired ratio
    < 4.341602320009343e-13.
No physical function was assigned an artificial signed symmetry
in m; the actual slope remains around -1.457731074e-15.

Replay reducer after all true receipts have been copied:
  python3 -W error e07_kl_wide_x_macro_q8_global_m8_join.py
  python3 -W error e07_kl_wide_x_macro_q8_global_mass2_gate.py
  python3 -W error e07_kl_wide_x_macro_q8_global_more_join.py minus8
  python3 -W error e07_kl_wide_x_macro_q8_global_more_join.py plus2e8
  python3 -W error e07_kl_wide_x_macro_q8_global_mass_cubic.py
For native recomputation, the three m8/minus8/plus2e8 Fourier
scripts generate actual input dyadics. The Arb native scripts
global_arb_mass.py / global_arb_mass_more.py take xradial 0 or 1,
xangle 0..13, or xradial 2, xangle 0..5. mass_more.py additionally
takes -1 or 2 (sign/multiple of 1e-8). No two threads required.
Set PYTHONPATH to the isolated python-flint location and
OMP/BLAS/vecLib/MKL threads to 1. The cold witness uses
e07_kl_wide_x_macro_q8_global_m8_forward_check.py.
