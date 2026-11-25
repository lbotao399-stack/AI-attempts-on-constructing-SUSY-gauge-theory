# Linear covariant-gauge control of the complete D2 subfamily

Keep the [two thermal fixtures](crossed_d2_fixture.md) and use the
family of free gauge covariances

    G_mn(l; alpha) = delta_mn/K + (alpha-1) d_m conj(d_n)/K^2,
    d_m=exp(i l_m)-1, K=sum_m |d_m|^2, l != 0.

Here alpha=1 is Feynman gauge. A linear plaquette is zero on the
pure gauge vector d; the linear improved clover inherits this
null after any componentwise scalar averaging. Every crossed
D2 link contracts with a linear curvature, so both crossed
values are unchanged **within this family of free propagators**.
This does not give gauge-invariant status to the isolated
diagram family. In particular the same-link internal pair in
the complete D2 subfamily need not be independent of alpha.

Write the diagonal same-link variance as sigma_m. Spatial symmetry
makes it common for directions 1,2,3 on this box; denote the value
by sigma_s. The exact variance difference is

    sigma_4 - sigma_s = (alpha-1) (1/384)
       sum_(l != 0) (|d_4|^2-|d_1|^2)/K^2
      = (alpha-1) 74612243/19478899440.

The last equality follows by rational summation of the 383
terms: spatial values of |d|² are (0,2,4,2), and temporal values
are (0,1,3,4,3,1). The common-variance component cancels by the
exact free D0 null. The excess time variance multiplies the
time-link portion of the D0 variation by -(sigma_4-sigma_s)/6
for SU(2). For the first fixture this portion is zero because
k1=k2=0. For the second it is -m4/2, including the complementary
c3²=1/2 from the improved F14; m4=psi^T C gamma4 xi and its ordered
contraction is -i/6 as follows from (gamma3+i gamma4)xi=0.
The external curvature covariance and two endpoint phases again
have product one. Thus the change in D2 O0 Y0 per color is zero
for the first fixture and

    -(i/72)(alpha-1) 74612243/19478899440

for the second. This makes a separate gauge-dependence check for
the rest of the perturbative computation. Do not infer the full
Ward response or the matched Q1 from it. To check this dependence
in the full calculation use a consistently gauge-fixed action
and all source and current terms, not merely the free covariance.
