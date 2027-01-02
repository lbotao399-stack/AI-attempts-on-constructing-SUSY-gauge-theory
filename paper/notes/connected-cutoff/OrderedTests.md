# Ordered time tests and the second sector moment

These are two reductions toward Steps 22 and 25. They do not give
an estimate on any lattice trajectory. They use the target's vacuum,
translations, analytic tube and normalization of field products.

## Fixed positive spacing

[WickStrip](WickStrip.lean) rotates the time arguments of a product of
compactly supported tests. All their supports fit inside a common
ball of radius \(R>0\). For \(k\) slots indexed from zero use
\[
 z_{j3}=-i\big(\epsilon(k-j)+w x_{j3}\big),
 \qquad z_{j\mu}=x_{j\mu}\quad(\mu\ne3).
\]
Whenever \(|\operatorname{Re}w|<\epsilon/(2R)\), the difference of
the imaginary parts of two time coordinates with \(i<j\) is at most
\(-\epsilon(j-i)+2R|\operatorname{Re}w|<0\).
All imaginary spatial differences vanish. Thus the whole compact
integration region lies in the tube, including at \(w=i\).

[HolomorphicSmear](HolomorphicSmear.lean) bounds the difference
quotients locally on a compact product with a closed disc and
differentiates the integral. For real positive \(w\) near zero the
test gives ordered Euclidean points. Use the continuation with the
label time factors stripped off, as in the integral defined in
[WickBoundary](WickBoundary.lean). A finite identity with entire
coefficients that vanishes there extends to \(w=i\). At this point
the continued arguments equal the target's shifted arguments exactly.
Taking the boundary value of each of the finitely many terms yields
the vacuum identity. The factors may have different arities, including
zero. No limit is taken through a coincidence at fixed \(\epsilon\).

For the divergence of a current, change coordinates by
\(y_{j3}=\epsilon(k-j)+w x_{j3}\). The time derivative of the test
brings \(1/w\), and \(\partial_{z_3}=i\partial_{y_3}\).
After multiplication by \(w\) the coefficients are \(i\) in the time
slot and \(w\) in the spatial slots. All four coincide at \(w=i\).
The identity on real positive \(w\) and its identification with the
renormalized lattice Ward test are still required.

## Translations at fixed probe scale

[SpatialPacking](SpatialPacking.lean) works with sector vectors \(v_s\)
and an arbitrary sequence of spacetime translations. Write \(U_{s,j}\)
for the corresponding unitaries. Vacuum invariance and Cauchy–Schwarz
give
\[
 n^2 |\langle\Omega_s,v_s\rangle|^2
 \le \left\|\sum_{j<n}U_{s,j}v_s\right\|^2.
\]
Assume integrable vacuum pairing, integrable squared norm and integrable
real cross terms. Let \(K\) be an upper bound on each integrated
off-diagonal real cross term. Integrating gives
\[
 n^2\int |\langle\Omega_s,v_s\rangle|^2\,dP
 \le n\int\|v_s\|^2\,dP+n(n-1)K .
\]
The second moment is at most \(K\). For \(v_s\) a product of two
bilinears on the vacuum, the right side uses four-point readings.
One can choose the translations separately at each scale. The bound
on the integrated cross terms must be proved in the physical model.
