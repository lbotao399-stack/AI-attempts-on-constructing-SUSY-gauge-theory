# Mesoscopic box cubics in the tuned flat AP transfer

Tile the spatial torus of side \(N\) by disjoint cubic boxes \(B\) of side \(R\mid N\). Write \(V=N^3,\ v=R^3,\ J=V/v\). For a fixed real canonical gluino row, form the three-color vector \(\Gamma_{B,a}=v^{-1/2}\sum_{x\in B}(R_{Bx}(U)\gamma_x)_a\), with a deterministic internal rooted tree transporter. The cubic \(W_B=i\Gamma_{B,1}\Gamma_{B,2}\Gamma_{B,3}\) is an exactly gauge-invariant odd self-adjoint unitary. Cubics in different boxes anticommute, since their CAR supports are disjoint; their gauge coefficients commute. Consequently \(W_f=\sum_B f_B W_B\) with real \(\sum_B f_B^2=1\) is also an odd unitary. This contact statement holds on the actual regulated Gauss Hilbert space.

At \(U=1\), in the flat quadratic Wilson fermion comparison, a box row has Fourier coefficient
\[
 a_B(p)=\frac{1}{\sqrt{vV}}\sum_{x\in B}e^{ipx},
 \qquad |a_B(p)|\le\sqrt{v/V}.
\]
At tuned bare mass \(m=\nu/N\), for either the free AP trace or its global color singlet projection, the separated diagonal of \(W_f\) at \(u/N\in[\delta,1-\delta]\) is bounded by \(C_\delta(v/V)^2\), uniformly in every normalized box smear \(f\). Indeed the free independent-color trace expands into triple momentum modes, with each spin/color vertex (including creation/annihilation orientations) bounded by a constant times
\[
 \left|\sum_B f_B a_B(p_1)a_B(p_2)a_B(p_3)\right|
 \le \sqrt J(v/V)^{3/2}=v/V .
\]
Complex conjugates in a vertex obey the same bound. Same-color contractions are absent inside each cubic; there are exactly three cross contractions, one per color. Each free reflected CAR two-point transfer at separated \(u\) is bounded by \(C[e^{-u E(p)}+e^{-(N-u) E(p)}]\) using occupation numbers, where the free Wilson energy satisfies \(E(p)\ge c|\widehat p|\) uniformly for these masses and \(p\) in the Brillouin zone. Hence the triple momentum sum is bounded by a fixed constant, not \(V^3\). Spin sums only multiply by a constant. The projected trace obeys the same bound since the invariant \(W_f\) preserves global singlets, its unnormalized separated numerator is positive term by term in a joint transfer/parity basis, and the unrestricted-to-projected partition ratio is bounded by the free excitation partition relative to the invariant vacuum.

The constant box smear \(f_B=J^{-1/2}\) attains the order \((v/V)^2=(R/N)^6\). In the canonical free momentum convention where the fixed row at zero momentum has unit creation matrix element (using the particle-hole convention when needed), the invariant zero-mode color triple appears from the invariant vacuum with amplitude \(v/V\). At its gap \(3|\log(1+m)|=O(N^{-1})\), it contributes at least \(c_\nu(v/V)^2\) at all stated lags; the free AP vacuum weight stays positive, also with the global projection. This argument uses the genuine thermal period, not a zero-temperature replacement.

The deterministic single-tree cost is still present. Within each box the exact electric derivative-square lower uses the mean tree distance of two uniform box sites, hence is \(\ge cR\) for \(R\ge2\). Each active edge belongs only to one box, so the bound for \(W_f\) is the weighted sum \(\sum_B f_B^2\) of the box bounds, also \(\ge cR\). No signed gauge Jensen is used. Thus fixed or mesoscopic trees interpolate between the local \(N^{-6}\) flat diagonal and the full-box \(O(1)\) diagonal, but do not retain an order-one flat separated signal at mesoscopic \(R=o(N)\). This is a free-reference scale obstruction for this construction, not interacting spectral suppression; it does not transfer the flat lower to the original local-Gauss AP theory, and no score or gate changes.
