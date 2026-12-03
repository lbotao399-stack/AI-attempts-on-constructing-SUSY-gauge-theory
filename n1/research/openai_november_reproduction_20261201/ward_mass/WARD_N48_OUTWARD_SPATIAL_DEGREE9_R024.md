# Outward N48 moderate-radius signed local E/M angular pair

At fixed quaternion radius \(r=6/25\), the [stable spatial-link formula](WARD_N48_STABLE_FINITE_RADIUS_EM_REPLAY.md) and [degree-nine exact spatial sphere rule](WARD_N48_SPATIAL_DEGREE9_REPLAY.md) allow enclosure of the true angular E/M pair rather than the difference of two floating near-cancellations. There are \(38^2=1,444\) angular pairs after fixing the common color axis. Both actual AP arcs and all \(48^3\) spatial momenta are included.

The executed outward pass encloses 34 time/site displacement kernels; maximum coordinate interval diameters are \(9.934\cdot10^{-11}\) for local blocks and \(4.660\cdot10^{-17}\) across the source/reader arcs. Radical node intervals were checked with integer arithmetic; the numerical weight enclosures enter the accumulated interval. The stable block arithmetic propagates induced-infinity norm balls with primitive-operation outward padding, bounds inverse solves by a posteriori matrix residuals, and uses explicit LU reconstruction residuals in the local determinant estimate. The near-identity solve bound was \(q<.226397\), and the maximum cross feedback norm was \(\|T\|_\infty<1.501\cdot10^{-14}\). Using \(s=-\operatorname{tr}(T)/2\), the omitted cross-Pf log terms have total absolute error at most \(24\|T\|_\infty^2/[4(1-\|T\|_\infty)]\). Computing the exponential-minus-one with the enclosed quadratic remainder preserves the small \((p-1)M_{\rm lin}\) term. The independent-angle mean of the removed one-bridge coefficient vanishes exactly by the safe spatial rank bound, bridge marking, and degree-nine quadrature.

In the same units as the earlier floating calculation (flat-Pf units, before common clover factors), safe rounded enclosures are
\[
 N_{\rm ang}\in(2.02111356,\,2.02111960)\cdot10^{-24},\quad
 Z_{\rm ang}\in(.95833295585,\,.95833296522),\quad
 N_{\rm ang}/Z_{\rm ang}\in(2.10898887,\,2.10899520)\cdot10^{-24}.
\]
The conditional signed angular vacuum and normalized local \(E/M\) signal are strictly positive at a noninfinitesimal radius. This does not integrate the radius or its exterior, and the local pair is not the complete Ward numerator. No change to the assessed gate.

For reproducibility, midpoint product errors use \(e_{XY}\le e_X\|Y_0\|+\|X_0\|e_Y+e_Xe_Y+(k+2)2^{-48}\|X_0\|\|Y_0\|\) for inner size \(k\). A computed midpoint solve \(y\) has error \(\le\|B-My\|_{\rm cert}/(1-q)\). If \(J=PM-LU\) is the reconstructed residual, \(z=\|J\|/(1-q)\) bounds the relative determinant factors between \((1-z)^n\) and \((1+z)^n\), in addition to pivot-product arithmetic. The external node/radius guard on the update was \(10^{-11}\) in row norm and the cubature weights used \(10^{-14}\) absolute guards. All these guards are applied before division by the enclosed signed vacuum.
