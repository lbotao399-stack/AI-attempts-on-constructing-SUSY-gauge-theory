# Enlarged heavy gap chart versus the practical N36 temporal defect floor

Use the native \(m=-1/2\) AP adjoint Wilson operator, without changing a single physical mark, determinant orientation or \(Z\). The radius-six defect definition and signed shifts are those of [the lattice plaquette gap chart](../majorana_elimination/WILSON_HEAVY_PLAQUETTE_GAP_AND_DEFECT_RANK.md); replace its defect threshold \(1/240\) only in a comparison regulator, not in the underlying operator. This packet proves a larger comparison chart and quantifies why it still cannot justify a small practical-cutoff bad omission.

## Improved threshold by comparing at a nearby Wilson mass

For a unit vector \(v\) supported on sites with \(\epsilon_{\rm loc}\le\delta\), put \(w=\langle v,Wv\rangle\ge0\). The existing expansion of \(D^\dagger D\) bounds the spin and Wilson commutator terms by \(18\delta\). The local norm statement follows since every signed path commutator acting on \(v\) is a path isometry and a plaquette chord at distance at most six from its input site. In an anticommutator \(\{t_\mu,t_\nu\}\) use the exact \(B_\mu^\dagger t_\nu B_\mu\) positive term, \(B_\mu=1-U_\mu\); the residual form costs at most \(\delta\|B_\mu v\|\). Repeat with \(\mu,\nu\) interchanged and average. Summing all six pairs, its cost is
\[
 \frac{3\delta}{2}\sum_\mu \|B_\mu v\|\le 3\sqrt{2}\,\delta\sqrt w.
\]
Here \(\sum_\mu\|B_\mu v\|^2=2w\), including the original AP sign. Thus at mass \(-u\), \(1/2\le u<1\),
\[
 \|D_{-u}v\|^2\ge u^2-18\delta+2(1-u)w-3\sqrt2\delta\sqrt w
 \ge u^2-18\delta-\frac{9\delta^2}{4(1-u)}.
\]
Use \(u=1-\frac32\delta\) and move back to the exact heavy operator by \(D_{-1/2}=D_{-u}+(u-1/2)I\), not by a change of measure. Then
\[
 \|H v\|\ge g_\delta=\sqrt{u^2-\tfrac{39}{2}\delta}-(u-\tfrac12)>0,\qquad
 0<\delta<1/28.
\]
The difference of the two terms' squares is exactly \(3/4-21\delta\). The chosen \(u\) optimizes the positivity threshold of this completed-square/mass-shift estimate: parameter \(a=1-u>0\) incurs \(a+9\delta^2/(4a)\ge3\delta\). This does not assert sharp physical admissibility. The case \(\delta=0\) holds by continuity.

Let \(P_\delta\) project onto the radius-six bad sites above \(\delta\). The good-support bound gives min–max rank at most \(\operatorname{rank}P_\delta\) below \(g_\delta^2\), and an invertible defect-only comparison \(H+iP_\delta\). In fact for \(0\preceq P_\delta\preceq P\preceq I\), unit \(v\) and \(s=\|(H+iP)v\|\le1/2\), one has \(\|P_\delta v\|^2\le s\), \(\|Pv\|\le\sqrt s\). Consequently
\[
 g_\delta/\sqrt2\le g_\delta\|(I-P_\delta)v\|\le \|Hv\|+\|H\|\sqrt s
 \le (\|H\|+2)\sqrt s.
\]
With \(\|H\|\le25/2\), the regular singular floor is at least \(\min(1/2,2g_\delta^2/841)\). One may use, for example, fixed \(\delta=1/29\), rather than take the boundary. When enlarging from \(1/240\), \(P_\delta\) is nested below the earlier regulator; convex interpolation to it obeys the same floor and can use the same oriented phase anchor. The bordered reconstruction of the physical \(H\) is unchanged. This is a defect-space conditioning result, not a gap for arbitrary unregulated configurations.

## Coercivity-compatible thresholds remain too tight for N36

At \(\beta=4\log36\), write \(\rho=\arcsin(\delta/2)<1/55\) for the good cap angle for every \(\delta\le1/28\). In [the finite stiffness floor](WARD_HEAVY_NATIVE_FINITE_STIFFNESS_DEFECT_FLOOR.md) use \(a_\rho\le2\rho^3(1+36^{-4})/9\). A rational Bessel-series comparison gives uniform upper bounds on \(a_\rho/\lambda_{\min,J}\):
\[
 \begin{array}{c|ccccc}
 J&1&4&8&12&16\\\hline
 \text{bound}&0.00010&0.00017&0.00090&0.013&0.44 .
 \end{array}
\]
In particular even the enlarged threshold gives \(K_{\rm bad}P_8\succeq0.9991 K_\beta P_8\). If native reflected full E/B sources have at most \(10\%\) ordinary kinetic weight outside \(P_8\), the absolute bad term is still at least \(0.89919\) of the actual native Gram. The argument is one original temporal cut, original signed \(Z\) and all marked endpoints, not a global probability statement.

The same negative conclusion applies to any smooth central multiplier \(v(\phi)\in[0,1]\) that equals one on the entire bad set: \(k_\beta(1-v)\) is merely another nonnegative kernel supported on the same compact good caps, with mass bounded by \(a_\rho\). Its convolution norm is at most this mass, so the sign-changing Fourier of the smoothed kernel does not help the low band. A pointwise upper smoothing of this exact event cannot beat the cap obstruction even if an implementation has improved regularity. It says nothing about a soft positive **spatial slice effect** or about signed cancellations in the original marked trace.

At the same \(N=36\), any sharp or admissible upper smoothing of the angular event with constant-representation bad eigenvalue at most \(0.1\lambda_1\) would require \(\delta>3/4\). Indeed for \(\delta\le3/4\), \(\rho\le\arcsin(3/8)<77/200\), and the same rational cap upper bound is strictly less than \(0.9\lambda_1\). Thus the cut compatible with this coercivity proof and a cut usable as a small practical absolute loss are separated by over one order of magnitude in chord. Next test a distinct same-source signed cancellation or a physically justified positive spatial effect; do not merely retune this absolute temporal defect. No actual current-relative high-mode measure, native Ward sign or score is asserted.

The independent checker uses an outward rational \(14.33<\beta<14.34\), positive Bessel lower sums, \(\pi>3\), and an explicit rational sine bound for both cap radii. It verifies 41 band comparisons, 88 optimized-mass margin identities, and the constant-channel test at \(3/4\).

## Direct rational bracket for the actual constant-mode transition

For native stiffness \(\beta=4\log36\), the unique sharp threshold \(\delta_{90}\) at which the constant bad eigenvalue drops to \(0.1\lambda_1\) lies in
\[
                    49/40<\delta_{90}<5/4.
\]
To verify directly, use \(x=1-\cos\phi\) and the density proportional to \(e^{-\beta x}\sqrt{x(2-x)}\) on \(0\le x\le2\). The bad interval is \(1-\sqrt{1-(\delta/2)^2}<x<1+\sqrt{1-(\delta/2)^2}\). At \(\delta=49/40\) that interval contains \(0.21<x<1.79\); the latter's normalized mass is in \((0.10399,0.10634)\). At \(\delta=5/4\) it is contained in \(0.219<x<1.781\); the latter's mass is in \((0.09266,0.09476)\). The checker applies one-sided square-root and exponential products on all 4,000 bins of width \(1/2000\), using the real monotonicity of each factor on either side of \(x=1\). It bounds the exponential one-step recurrence using \(14.33407<\beta<14.33408\) and a directed alternating series, and does not perform numerical cancellation of the vacuum coefficient. These values sharpen the screening conclusion for the constant channel only; higher mode requirements may be stronger.
