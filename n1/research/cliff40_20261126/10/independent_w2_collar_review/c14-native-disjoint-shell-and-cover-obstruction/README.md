# C14 genuine nonp complement shell and a wider signed receiver

Original N=6 AP beta8, all real |m|<=1/41472 and the same conditional
branches, original source, w repair, actual P_free(m) and physical
denominator as E07_KL_WIDE_X_COMPLETE_SPHERE_TARGET_MASS.md. Preserve
full p/r chord-.002 caps (all relative r directions), full x, the true
moving w tube and other 61 physical nonp caps. Increase 835 quiet caps
from chord 2.4e-9 to 2.49e-9; increase 2989 physical clover-only caps
from chord 4e-10 to 7.94e-10. These are gauge-fixed independent
physical degrees of freedom, not a root gauge rotation. S denotes the
enlarged nested box minus the entire former box, with identical other
coordinates. The shell is disjoint as a set; do not add overlapping
per-coordinate shell estimates.

The exact rational replay reuses the signed frozen cubic mass bound.
Haar centered first tangent cancellation uses the original weighted
integrand, not an independent Pf/W assumption. Recalculate previously
proved quadratic estimates at *new* chord radii, with J=2.22, L=.68,
C=1.73, Y=.000612 and P=1.052. The variable pad components are
1.53329512754e-17 and 1.65251452542e-17. Recalculate last-61 native
cofactor/source Hessians (not last 62 including r), using verified
C<51, S<.0021, J<3 and full-angle Pf/P_free<8. Total pad
<3.27579955138e-17. All new ordinary nonp operator variations fit the
exact existing guard, 16*2.49e-9<4e-8. The other reparametrized q move,
w and physical links are unchanged, with their original transport pad.

For the signed mass of S, subtract an old-domain *raw upper*, in
the same frozen common scale; do not subtract independently normalized
signed ratios. If Vnew and Vold are the physical product Haar volumes
of the changed links, raw per Vnew is at least
F_lower - pad_new - (Vold/Vnew) * (F_upper + pad_old).
The positive frozen radial p/r/x weights and actual H(w) and
P_free(m) are common to both sets. The strict local lower is
7.49725793818e-19 common raw and 4.08184043301e-16 original repaired
same-law ratio. The ratio uses original D<9 and H/W_mark>4900.

Density comparison reuses the original same-mass positive Pf branch,
with bounded original log drift from each normalized flat nonp
reference. Its Pf part is 7776*3*d/(1-3*d), d=16*max radius,
from the full matrix log with a Pf half-trace. The Wilson log change is
at most 48*sum chord (each real link occurs in six original faces).
The total ratio of S's original D to old D exceeds 10^2710, using
true chord density proportional to s^2 sqrt(1-s^2/4). This enormous
relative gain does **not** imply material ambient support.

A quantitative obstruction: let A contain the same controls and
open the same 3824 coordinates to chord .001. The original positive
Pf persists since 3*16*.001<1 along this actual homotopy. Comparing
against the same raw fixed nonp field gives combined log drift <600
between A and the small domain; Haar volume easily beats that.
D_A / D_S >10^68000. On S, the full x rank-8 sign-continuous Pf lower
and the small p/r/q/nonp operator and Wilson bounds give D lower .02
in common units. On the actual w tube, .006 bounds sin(theta_w) H
by the native Bessel/Fourier tail lemma; sin(theta_w)>.499e-6 and
W_mark>.99, hence H/W_mark<13000. The exact same-scale N upper then
gives 0<N_S/D_A<5e-68011. In particular, even a negative
N_(A minus S)/D_A <= -5e-68011 would overwhelm the new positive shell.
A sufficient positivity condition for A is
N_(A minus S)/D_(A minus S) > -4.08184043301e-16*D_S/D_(A minus S).
This is an exact signed receiver for the broad complement, not a sign
estimate on it. A is also not the full ambient domain.

Replay in native/:
  python3 -W error e07_kl_wide_x_sphere_native_clover_shell.py
The JSON pins used source and data receipts. No new native solves or Git.

For receipt replay, run `python3 -I -B restore.py` inside native/ before the checker. This simply restores the unchanged original source geometry. The regenerated exact result byte-matched the source receipt.
