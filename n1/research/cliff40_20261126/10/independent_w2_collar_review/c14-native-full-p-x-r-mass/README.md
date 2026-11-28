# Full physical p / x / r angles, fixed original w, same macro Q complement

Native N6 beta8 anti-periodic background. x is entire SU2, p and
r each are the full original physical SU2 chord-.002 cap, quiet
Q=U0(0,0,0,1) throughout entire true Q exterior outside chord .001;
w fixed exact positive color3 Cayley 2.5e-7; all other exterior
links fixed. Not ambient fields, varying w, or continuum assertion.

Original gauge/source justification. At fixed w along color3,
global color SO(2) conjugations preserve the full physical x/r/Q
laws, the rooted physical Dirac/Pf branch and original trace source.
Other exterior links outside the named positions are identities
in this chart. All physical p observables after those integrations
therefore depend only on the p scalar a and polar angle c=n_p·e3,
not its azimuth. This is actual conjugation covariance of the
adjoint/color contraction, not exchanging signed weights. Original
six p Wilson faces depend only on a; the removed quiet cap is
color-invariant too. Q and r still share the native pointwise
Schur in all arithmetic.

Before exact radial p extraction, pair each genuine direction
n and -n at the SAME p scalar a. The root physical B reads exactly
one p vector, so B flips between paired directions and is linear
in sin(theta_p). The sgn-even *paired signed* numerator is a raw
quaternion polynomial degree<=5 (Pf/cofactor <=4, B supplies <=1)
with at least two powers of p vector. Under quaternion antipode
p→-p the adjoint operator and observed clover are unchanged, but
B flips, so total p degree parity is odd. The paired resulting
function is exactly sin²(theta_p) a times affine in a². Apply
the already verified original one-node signed p radial identity
AFTER the pair. This single p node is not used to approximate
the physical denominator. Same-law D uses directly evaluated
pstar angular averages and a prior genuine uniform operator
transport bound across original p radial, valid in all colors.

After pairing, polar angular dependence is an even polynomial of
degree<=4 from azimuth SO(2) invariance. Native exact Haar
p-angular rule is normalized Gauss-Legendre in c:
  c=0, weights 4/9; c=±sqrt(3/5), weights 5/18 each.
The c=0 anchored response reuses the existing genuine old
equatorial full x/r result (already closed by its physical color3
halfturn). New points are the genuine antipodal pair
n=(sqrt(2/5),0,sqrt(3/5)) and -n; the negative transverse component
is equivalent by true SO(2) rotation, not assumed identical
before completing x/r/Q. Complete 34 physical x bases, 34 native
r bases and 72 Q nodes, per new sign and per mass; 166,464
new directed atoms for each full tilted p pair. Exact two nested
quartic angular interpolation identities remain validated for
each physical p-star anchor. Original N,D and .001-cap N,D stay
in common units, then true small quiet Q is subtracted before all
p, x, r averaging. No independent ratio products.

Zero mass PASS:
  full original raw N >3.3646536190211755e-17,
  true D in (.9315634372047491, 1.0420149508648441),
  standard repaired N/D >1.582204047986083e-13.
Tilted paired normalized physical p radial raw is
3.3646536190206229e-17, orthogonal original 3.3646536190218663e-17.
Their closeness is observed in actual directed tests, not used as
a symmetry under rotation of w relative to p.

Bare-mass continuation plan: use all actual signed nodes
-1e-8, +1e-8, +2e-8 at the same new tilted p pair, plus verified
m0; reuse previous genuine equatorial massive data. Previous
compact free AP x/Q, p-root-port norm bounds, analytic relative
Pf disk and real original denominator transports are independent
of p color orientation. Full p angular integration itself
pairs n and -n, so the same p-even bound on complex F and signed
cubic Cauchy remainder hold without assuming m-even.
All computation single CPU thread and no Git.

Final continuous real full bare-mass target PASS:
  every |m|<=1/41472 has
    3.359621839915294e-17 < common signed raw N
      < 3.369685398127057e-17,
    .9314440034398193 < original D < 1.0421485625132473,
    3.17119854385699e-13 < real physical fixed-w repaired ratio
      < 4.34160232000846e-13.
The signed real three polynomial variations are respectively
3.514976548951858e-20, 2.614792889387235e-24,
and 1.047320464130274e-28. The true p-even Cauchy complex bound is
unchanged, R=.25, M<.000174593; the justified fourth
remainder is 1.516541067167094e-20. All calculations use
explicit signed m nodes, not mass reflection. Original real
N,D,capN,capD tilted p at m=-1e-8 independently compared with
literal original forward r→Q: all 72 genuine quiet atoms agree
in the enclosures. Fresh atoms 4 signed/zero masses ×166,464 =
665,856 (excluding cold witness). Single CPU, all workers stopped.

Replay after already pinned equatorial receivers and all 272
native tilted x base files have been collected:
  python3 -W error e07_kl_wide_x_macro_q8_global_polar_join.py 0
  for m in -1 1 2; do
    python3 -W error e07_kl_wide_x_macro_q8_global_polar_join.py "$m"
  done
  python3 -W error e07_kl_wide_x_macro_q8_global_polar_mass_cubic.py
The native directed runner global_arb_polar.py uses arguments
xradial, xangle, p sign, and signed mass token: m=-1,0,1,2 with
units 1e-8. Run xangle 0..13 at xradial 0,1 and xangle 0..5
at xradial 2. Both p sign ±1 at each must be physically computed.
Original certified Fourier plus previous original N6 physical source
inputs; Arb must be in isolated PYTHONPATH and one-thread settings.
