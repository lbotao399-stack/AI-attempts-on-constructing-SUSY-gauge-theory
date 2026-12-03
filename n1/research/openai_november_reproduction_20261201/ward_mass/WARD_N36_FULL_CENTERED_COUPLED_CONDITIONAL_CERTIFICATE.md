# N36 complete centered coupled-sink Ward rows: proof and replay

Fixed-flat exterior, \(N=36,m=-1/2,t=12\), temporal AP and original clocks \(h=11,12,13\). Three variable spatial \(x_1\)-links at \((0,0),(12,0),(13,0)\) in time/site notation. This is the native *pinned-origin* finite conditional, not the unrestricted exterior or a mass root. Results in original flat Pfaffian reference divided by the actual gauge Wilson mass (not by the sea yet):
\[
 P_{\rm raw}\in[-9.53,-2.85]10^{-51},\quad
 \widehat\delta_{\rm raw}\in[-1.914,-1.351]10^{-49},\quad
 Z_{\rm raw}\in[.97483440,.97483447].
\]
Hence both full centered conditional determinants are strictly negative also after dividing by \(Z_{\rm raw}^2>0\). The desired determinant sign is the opposite, so this support is not a joint favorable sign witness and no uniform endpoint follows.

## Physical stencil and controls

The replay keeps all eight magnetic sites from the two \(\Gamma_{12},\Gamma_{13}\) profiles \((x_1=0,1),(x_i=\pm1)\), and both electric sites \((x_1=0,1)\) with residual spatial coordinates zero. At each \(h\), ordered electric leaves are \(q_hq_{h-1}^{-1}+q_{h+1}q_h^{-1}\) on left and \(q_{h-1}^{-1}q_h+q_h^{-1}q_{h+1}\) on right, imaginary parts divided by four. The shared plaquette products remain literally ordered. \(q_0\) electric cancels exactly; \(q_0\) magnetic carries the original Gamma source. Sink magnetic is zero at \(h=11\). The Euclidean \(P_\sigma\) trace of the recovered sink-\(\Gamma\), propagator, source-\(\Gamma^\dagger\) product comes with \(\sigma\) when written this way, i.e. the original minus sign before conjugating the anti-Hermitian source. Normalize every spin projection by \(36^{-3}\).

The implementation was checked with both sink links and source fixed to \((399,0,0,40)/401\): vacuum-divided rows match the independently archived signed reference \((-9.32584922\,10^{-14},1.82786565\,10^{-13},2.50615802\,10^{-13},0,-1.78135996\,10^{-13},-2.14739611\,10^{-14})\), and the common relative Pfaffian is approximately .993142201658509. Removing the upper active link gives the exact two-link zero determinant control \(P=0\).

## Deterministic replay and interval inputs

The midpoint routine is `replay_n36_full_centered_cheb.py`, the outward AP replay is `verify_n36_full_centered_ap.py`, and the directed positive error budget and determinant assembly are `verify_n36_full_centered_budget.js`. The Python scripts require NumPy and SciPy; use `OPENBLAS_NUM_THREADS=1`. The cubic source angle and radius are eliminated exactly as in the [local coupled interval certificate](WARD_N36_COUPLED_SINK_LOCAL_INTERVAL_CERTIFICATE.md), at fixed artificial radius 1/4 and six sphere axes, then rescaled by the true Bessel moment. The sink rule and directed node check from that local proof apply because all ordered raw one-history rows again have degree \(\le9\) in each sink quaternion, including the ordered shared electric bilinear. This uses \(e^{\beta[5\Re q_2+5\Re q_3+q_2\cdot q_3]}\), not independent sink measures. The 250-by-250 Cheb-II and GL5 latitude rule retains 28,470 nodes; omitted normalized Wilson mass is \(<1.34\,10^{-17}\). Positive shifted Taylor degree 330 for the outer base and 160 for the shared factor gives exactly integrated outer degree \(\le499\); inner degree 480 gives \(\le489\). The exponential shortfalls, interval weights (\(<3.25\,10^{-11}\) relative), and quaternion and solve errors are unchanged from the local replay. All actual solves give guarded residual \(<5.42\,10^{-12}\), guarded LU \(<6.28\,10^{-12}\), D-assembly guard \(<1.91\,10^{-12}\), and approximate determinant \(>.60\). The Pfaffian orientation is the positive whole-fiber branch from the two single-bond dress norms and off-diagonal gap, not a signed averaging convention.

The explicit normalized raw cubic spin projections \((+,-)\), rounded here with substantial slack, are
\[
 \begin{array}{c|rr}
 h & G^B_\sigma \;(10^{-25}) & G^E_\sigma\;(10^{-25})\\
11 &(0,0)&(-4.457481836192,-2.608005597296)\\
12 &(1.956512861699,2.707472412628)&(-.658866793804,-.376062218666)\\
13 &(.263426003707,.388238158446)&(.792739998619,.431245362668).
\end{array}
\]
Independent 35,85,100 central Gaussian node floating replays match. A second diagnostic expanded the Pfaffian coefficients as the exponential of \(-\sum z^{2j}\operatorname{tr}(K^j)/(2j)\), where \(K=X_B G_{BA}X_A G_{AB}\). Using the degree-seven 26-point sphere rule (6 axes weight \(1/21\), 12 edge midpoints weight \(4/105\), 8 cube vertices \(9/280\)) and the exact common \(E[t r^4]\) radial replacement in grades 5 and 7, their maximal floating row magnitudes were \(6.275\,10^{-39}\) and \(8.320\,10^{-51}\). The certificate does not assume those tiny numerical cancellations; it uses the uniform all-\(\ge5\) positive majorant described below.

## Per-spin metric and determinant enclosure

Use \(\|X_A\|\le2.15,\|X_B\|\le2.75,\|G_{AB}\|,\|G_{BA}\|\le4.1\,10^{-6}\). Upstream projection-free bounds (columns \(G_{As},G_{Bs},G_{rA},G_{rB},G_{rs}\)) are
\[
 \begin{array}{c|ccccc}
 11&.474&9.1\,10^{-6}&1.72\,10^{-5}&.1872&3.81\,10^{-5}\\
 12&.474&9.1\,10^{-6}&7.55\,10^{-6}&.5391&1.675\,10^{-5}\\
 13&.474&9.1\,10^{-6}&3.35\,10^{-6}&.5391&7.44\,10^{-6}
 \end{array}
\]
with operator error caps in the same order \(1.1\,10^{-10},8\,10^{-15},(7,6,6)\,10^{-15},1.2\,10^{-10},(15,12,12)\,10^{-15}\); cross-cluster errors \(\le5\,10^{-15}\). These came from the directed free AP replay at all spin/pin endpoint displacements, not a finite partial spatial sum.

For fixed \(h\), use \(u=G_{Bs}-G_{BA}X_A G_{As}\), \(v=G_{rA}-G_{rB}X_B G_{BA}\), \(M_1=G_{rs}-G_{rA}X_A G_{As}-G_{rB}X_Bu\), \(F_3=vX_A G_{AB}X_Bu-\tfrac12\operatorname{tr}(K)M_1\). Product perturbations are bounded by \(e_A(\|B\|+e_B)+\|A\|e_B+10^{-11}\|A\|\|B\|\); trace one-half times 4 for true (rank 8) magnitude and 24 for the difference (dimension 48). The complex product rounding bound remains far below the supplied coefficient even after conversion from Frobenius to operator norm (at most 120 matrix rows or summation width in the source blocks). Dress errors \(<2\,10^{-9}\) and relative Pf errors \(<2\,10^{-8}\) follow from the common verified residuals, inverse norm \(<2.14\), and exact quaternion input bounds; use \(4.1\,10^{-8}\) relative for their product with weights/pins, including the Bessel multiplier. At the artificial radius the source pin norm is \(<.177\), the source radial replacement is \(<.56\), every true sink magnetic/electric spin pin has norm \(<.708\), and spin trace factor is two. The extra two accounts for vacuum factor \(p_Ap_B\le2\). Divide by \(36^3\). The resulting cubic error caps from the positive product recurrence are below \((1.18,.84,.59)\,10^{-26}\) respectively at \(h=11,12,13\).

For the geometric tail write \(\tau=xyg^2\), \(M=\) the positive norm expression for \(M_1\), \(B=\) the positive norm product for \(vX_A G_{AB}X_Bu\). Use the same true reader-rank coefficient majorant \(M[(1-\tau)^{-4}-1-4\tau]+B[(1-\tau)^{-5}-1]\), bounded by positive series (not catastrophic subtraction). The source bridge rank 8 is enough for the exponent 4. Restore \(p_Ap_B\le2\), actual source and sink norms each \(.708\), trace factor two and volume. This gives tails \(<(4.0,2.9,2.0)\,10^{-28}\). Normalized quadrature and omitted mass errors are \(<10^{-28}\) even with the uniform cubic cap \(<2\,10^{-19}\) per spin after volume. Thus a common fully conservative bound for **each** individual raw spin projection at the three clocks is \((1.3\,10^{-26},9\,10^{-27},6.5\,10^{-27})\). It includes arithmetic, tail, and quadrature. Magnetic h11 is exactly zero.

Let \(b_\sigma=G^B_\sigma(13)/2,\ t_\sigma=(G^E_\sigma(13)-G^E_\sigma(11))/2\). The actual electric-only \(\tau=(t_++t_-,t_+-t_-)\) and centered \(s=(b_++b_-,b_+-b_-)-\tau\) are formed from the same signed means. **Preserve** the exact cancellation \(P=2(b_+t_--b_-t_+)\). Treating \(s,\tau\) as six independent interval outputs would waste this cancellation and fail to certify \(P<0\). For \(\widehat\delta=c_1\tau_2-c_2\tau_1\), independent radius \(4e_{12}\) for each \(c_i\) and \(e_{11}+e_{13}\) for each \(\tau_i\) suffices. Evaluating those interval products gives the stated negative intervals.

Finally the exact normalized gauge mean of the decoupled vacuum comprises \(E_{6\beta}p_A\) and the joint sink vacuum \(\mathrm{Pf}_B\), not an independent-sink approximation. With \(c=4d(1+d)\), \(E_{6\beta}p_A=1+2cE r^2+c^2E r^4\), where outward Bessel bounds give \(E r^2\in[.03427532951148,.03427532951151]\), \(E r^4\in[.0019352367003359,.0019352367003370]\). The directed-discrete mean is \(.9748344317353635\) before the local Pf numerical uncertainty and the exact cross-loop determinant. The actual global vacuum factor relative to the decoupled one is \(\det(I-K)^{1/2}\), \(\|K\|<9.94\,10^{-11}\), rank at most eight; the factor differs from one by \(<4.1\,10^{-10}\) by the same log expansion. Both signs remain positive on the fiber. With the local Pf errors and the normalized quadrature bounds this gives stated \(Z_{\rm raw}\).
