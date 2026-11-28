# Original-law two-sector full-mass support expansion

Use the verified C14 original AP N6 beta8 matched p/r chart and complete
mass interval |m|<=1/41472. Fix the previously verified support for all
nonquiet coordinates (including true w rotating tube, full x Haar,
2989 bulk and 63 final physical caps). Change only the 835 true quiet
center-I physical caps, simultaneously, from chord 1e-9 to 2.4e-9.
Retain actual Wilson, normalized Pf/free, true signed cofactor and
the original unmodified physical denominator. No averaging of separately
normalized p/r ratios.

For each quiet coordinate split centered Haar into A (chord ≤a=1e−9)
and B (a<chord≤b=2.4e−9), with all SU2 directions retained. Every
product cell in these two radial choices has exact vanishing first
tangent conditional on arbitrary fixed previously released coordinates:
Haar direction is centered and the true Pf/W still belongs inside the
differentiated integrand. For any A or B cell, the half radial
geodesic second moment is bounded by
  (3/10)*(b^5-a^5)/(b^3-a^3)/(1-b²/4).
This uses exact chord Haar density proportional to ρ² sqrt(1−ρ²/4),
whose decreasing correction reduces the r² mean relative to ordinary
three-dimensional radial measure, and θ²≤ρ²/(1−b²/4).
No claim of conditional independence after real Pf/W weighting.

Replaying the native quiet endpoint Cauchy and tangent-state slack at
b=2.4e−9 gives Hessian ≤.941014 and pad <1.730858e−18. The earlier
bulk cap proof is replayed using the new maximum available neighboring
width and coupled Dirac slack: pad <2.590679e−18. The last-axis original
Pf high-x and phase guards are revalidated at the new admitted shape;
their own pad remains <6.60636e−19. With actual w pad and full-target
directed frozen continuum, the raw common paired half-sum on **every**
mixed cell is <−3.99697e−19, with repaired original same-law ratio
<−2.17613e−16. The cells partition the enlarged domain up to null
boundaries; in particular the entire enlarged support minus the old
all-inner geometric cube is strictly negative, not just the all-shell
example. The result does not require enumerating the 2^835 cells.

Uniform original-law denominator share (not an absolute-volume estimate):
conditional on arbitrary actual nonquiet coordinates, whole x and any
target m, compare the true original D at quiet field to the same
configuration with quiet link centers. Their exact Dirac perturbation
norm is ≤14b (actual endpoint incidence seven), original full-angle
G<3, and real Pf/W are positive in both states. The log-Pf change is
bounded by 7776*3*(14b)/(1−3*14b); literal quiet Wilson face tally adds
at most 8*6*835*b. Total log drift <.000881, so replacing any geometric
quiet share by true denominator share costs a factor at most two.
The geometric inner/full share per axis is at most
`(a/b)^3/(1−b²/4)`. Its 835th power times two is <10^-951.
Thus the actual negative outer tail carries >1−10^-951 of the original
positive denominator *of this enlarged matched support*. Because the
weighted comparison is uniform in every external conditioning, it is
valid after their genuine integration and both arms. It says nothing
about this support's absolute share of ambient AP measure, nor about
the sign outside the enlarged domain.

Replay from the restored original C14 replay tree:
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_quiet_annuli.py
  python3 -W error e07_kl_wide_x_bulk_clover_annuli.py
  python3 -W error e07_kl_wide_x_two_sector_quiet_gate.py
