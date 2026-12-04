# N36 native non-Cartan Ward stencil with a purely mixed central reading

This extends WARD_NATIVE_LAG11_ORTHOGONAL_PULSE **on the very same two-pulse field**. Keep the original \(N=36,m=-1/2,\beta=4\log36,t=12\), AP fermion seam, bilateral spatial normalization \(36^{-3}\), 36-origin average, and native split-spin clover rows. The background has one spatial bond at time 0 with quaternion \(q_0=(399+40\mathbf i)/401\), and the same bond at time 11 with \(q_{11}=(399+40\mathbf j)/401\). Their based plaquette commutator is nontrivial; the action relative to flat is \(\beta(24/401)\). This is not a fixed-source-origin or averaged-determinant computation.

## Complete support at the three adjacent clocks

For pulse \(r\in\{0,11\}\) the magnetic time profile is \(+\sin\epsilon\) at \(r\), and the electric entries are \(+\sin\epsilon\) at \(r-1\) and \(-\sin\epsilon\) at \(r+1\), where \(\sin\epsilon=40/401\). Every native clover contributing at ordered lag \(11,12,13\) has source from pulse 0 and sink from pulse 11. The full list of (source, sink) pairs, the first clover label being the sink, is:

| Lag | Marks and clock pairs | Product in \(\sin^2\epsilon\) units |
|---:|---|---|
| 11 | \(EE\): \((-1,10),(1,12)\); \(BB\): \((0,11)\) | \(+1\) each |
| 12 | \(EB\): \((0,12)\); \(BE\): \((-1,11)\) | \(-1,+1\) |
| 13 | \(EE\): \((-1,12)\) | \(-1\) |

Gauge support is periodic, while the exact fermion evaluation uses the AP lift of these pairs. Lag 12 has identically zero \(EE\) and \(BB\) even though both mixed rows are nonzero. So discarding all mixed rows would force the central vector to zero and lose the orientation test **on this same field**, irrespective of the precision on diagonal entries. This is a native fixed-background realization of that failure, not a claim that the ambient positive transfer has these entries.

## Selected solve and independent sign checks

Use the exact finite-mesh AP scalar Green function \(H_l\), and the prior 24-dimensional real selected \(K=I+G_{SS}V\) with one common factorization. The full relative Dirac determinant is \((\det K)^2\), and orientation from the heavy flat anchor makes \(p(U)/p(\mathrm{flat})=\det K>0\). Use the same spatial clover supports, leaves, seam phases, color rotations, projectors, and source sign on each side. Six time/label pairs and two spin components give at most twelve right-hand sides (identical right classes can be cached).

In the real two-spin frame, \(E=\gamma_0\gamma_1\) has row \(u\) supported on column \(1-u\) with coefficient \(\sigma_u=+1,-1\), and the right \(E^\dagger\) column has the same sign. Each \(B\) insertion has the same one-sided reduction as the lag-11 calculation: at selected endpoints \(BG\) contributes \(+2\gamma_1 T_l(x)\) and \(GB\) contributes \(-2\gamma_1 T_l(x)\), where \(T_l(x)\) is the transverse \((\sin^2p_2+\sin^2p_3)H_l\) sum. In the one free mixed term the Clifford contractions give \(-2\gamma_0\) for \(EB\), \(+2\gamma_0\) for \(BE\), before the \(\sin^2p_k H_l\) factor and ordered clover profile signs. For example \(E(-i\gamma_k)(2i\gamma_1\gamma_k)=-2\gamma_0\) and \((2i\gamma_1\gamma_k)(-i\gamma_k)E^\dagger=+2\gamma_0\) for \(k=2,3\). Thus the selected correction is the full \(LG_{\cdot S} VK^{-1} G_{S\cdot}R\) with the electric sign applied on exactly its own side; unlike the aligned calibration, the orthogonal pulse source colors require the complete selected cofactor contraction. The checker independently replays these signs in the complex Clifford algebra, enumerates clock pairs on the original AP cylinder, then matches every old lag-11 output for aligned and orthogonal axes before checking the new entries.

## Directed results in common units

Report every raw signed row after division only by the one common flat oriented Pfaffian. Zero rows not shown are exactly zero. Both nonzero center mixed partners in each spin have overlapping identical displayed directed intervals; no identity at other fields or clocks is claimed.

| Lag | Mark | Spin + | Spin − |
|---:|---|---:|---:|
| 11 | \(EE\) | \(-1.52178056535525\,10^{-26}\) | \(+2.58841696235484\,10^{-28}\) |
| 11 | \(BB\) | \(+2.07439238669252\,10^{-27}\) | \(-4.74888812930736\,10^{-28}\) |
| 12 | \(EB\), \(BE\) each | \(+1.73813134461668\,10^{-27}\) | \(-9.75408165447421\,10^{-29}\) |
| 13 | \(EE\) | \(+1.45637854753022\,10^{-27}\) | \(-2.00346073294481\,10^{-29}\) |

The replay contains the exact outward intervals at scale \(10^{-72}\). With the native center and stencil, reconstruct \(\tau=\partial_t(EE+EB)\), \(s=\partial_t(BE+BB-EE-EB)\), converting each to spin (sum, difference), and \(c=EE+EB+BE+BB\) to (difference, sum). Then \(P=\det(\tau,s)\), \(\widehat\delta=\det(c,\tau)\). The determinants when inserting **this same fixed field in both history slots**, in units \(p(\mathrm{flat})^2 10^{-72}\), are
\[
 P\in[-3669942330448281288,-3669942330448281286],\quad
 \widehat\delta\in[4222274373376183256,4222274373376183258].
\]
The full joint integrand multiplies these by \(\exp[-2\beta(24/401)]\). No fixed-field quotient or sign is the unrestricted independent-history calculation; neither surrounding exteriors nor the Haar average are controlled here. This gives a code benchmark for the central mixed measurement and does not establish B08.3.3, any actual tuning, or any score credit.
