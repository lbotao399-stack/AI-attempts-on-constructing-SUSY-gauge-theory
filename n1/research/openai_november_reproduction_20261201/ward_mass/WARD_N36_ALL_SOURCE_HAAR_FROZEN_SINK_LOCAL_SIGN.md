# Opposite N36 local spin signs after the full source-link Haar integral

This is the original \(12\)-clover fixture of [the both-angle leading calculation](WARD_N36_TWO_ANGLE_LEADING_SIGNED_CLOVER.md), at \(y=(0,0,1,0), x=(12,0,1,0)\), one direction-one bond at each pin time, the fixed-flat exterior and \(m=-1/2\). Integrate the entire independent source link with its preferred \(6\beta_N\) gauge tilt. Freeze the later single sink quaternion to \((399,0,0,40)/401\). The result concerns the original ordered local marked Pfaffian coefficients in the two \(P_\sigma\) spin projections, in flat vacuum units and divided by the source gauge mass, **not** divided by a conditional signed vacuum. These are not the complete spatial/temporal Ward rows.

In the physical crossing expansion, after source integration only three, five, and seven bridges remain by [the source degree theorem](WARD_N36_COMPLETE_SOURCE_HAAR_MOMENTS.md). At order three the scalar contraction is unchanged by conjugating the single residual sink together with its pin. Thus its angular average equals the fixed-axis value. The one-dress epsilon projection at both ends multiplies the earlier small-radii coefficient \(\alpha_\pm\) by the exact radial dressing
\[
 E_{6\beta}[t_0 r_0^2 L_0]\ \cdot\ t_s r_s^2 L_s ,
 \qquad L_f=1+4d(1+d)r_f^2 .
\]
The result includes the crossed Pfaffian term, not the propagator alone. The outward AP coefficients for the original endpoint and spin matrices are
\[
 \alpha_+\in[8.4525533276,8.4525533339]\,10^{-19},\quad
 \alpha_-\in[-3.5242967001,-3.5242966992]\,10^{-18}.
\]
Here \(\operatorname{tr}(gL_1gL_2)\in[7.54747356409,7.54747356520]10^{-12}\). The local scalar \(d\in[-.0316869055965674,-.03168690559253093]\); the source moment is in \([.03305980475615,.03305980475727]\). The total radial product is \([.00032691086915434,.00032691086916546]\).

For replay the free AP spatial momentum at each of the \(36^3\) points has \(a=3.5-\sum_j\cos p_j\), \(S=\sum_j\sin^2p_j\), \(\Delta=\sqrt{((a-1)^2+S)((a+1)^2+S)}\), \(\rho=2a/(a^2+1+S+\Delta)\). Use
\[
 T_d=(\rho^{|d|}-\rho^{36-|d|})/[(1+\rho^{36})\Delta]
\]
inside the actual short displacements and the AP extension. The scalar time coefficient is \(a T_d-(T_{d-1}+T_{d+1})/2\), the temporal gamma coefficient is \((T_{d-1}-T_{d+1})/2\). Multiply those by \(\cos(p\cdot z)\); the spatial coefficients are \(\sin p_j\sin(p\cdot z)T_d\), with the common \(36^{-3}\). Assemble the exact spin trace of the cited leading formula. The outward binary replay inflated each operation by \(|x|2^{-50}+2^{-1022}\); it used 24-term Taylor recurrences on reduced angles \(\le\pi\) with \(10^{-36}\) tails, sign-checked square roots and a bracketing \(\pi\) interval. The source moment used \(6\beta=48(\log2+\log3)\) from positive atanh series and the positive Bessel recurrence to \(k=250\) plus a geometric tail.

The \(\ge5\) bridge tail has a uniform source radius bound. In [the two-cluster bridge majorant](WARD_N48_PROMOTED_WHOLE_SPHERE_BRIDGE_REMAINDER.md), substitute \(x=y=2.15\), \(g=3.41\cdot10^{-6}\), \(c=2.42\cdot10^{-6}\), \(s=1.71\cdot10^{-6}\), \(l=.842\); these are the N36 free AP block bounds in the same units, with the isolated dress at most 2.15 and each isolated vacuum at most one. Both clusters have one active bond. The corresponding values obey \(M<2.165\cdot10^{-5}\), \(B<1.164\cdot10^{-15}\), \(\tau<5.376\cdot10^{-11}\). The pretrace tail is \(<9.5\cdot10^{-25}\); multiplying by the rank-two spin trace and the local clover pin norms (their product \(\le r_s/16\)) gives \(<1.2\cdot10^{-26}\). Combining it with the cubic and allowing slack gives the opposite signs
\[
 I_+\in[2.75,2.78]10^{-22},\qquad I_-\in[-1.16,-1.14]10^{-21}.
\]
This proves strict signs for the indicated full-source Haar **local** cofactor and one frozen sink. It is not a sign for the coupled two-link sink, exterior Haar or the full current determinants.
