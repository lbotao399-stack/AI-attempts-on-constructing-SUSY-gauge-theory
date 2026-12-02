# Polynomial likelihood cost through branch jumps

At a native ratio \(L=3^d\), condition on the original fine gauge field \(U\), all tag seeds and all noise primitives apart from a bounded set \(J\) at one stage. Recompute actual tags in every downstream branch according to the fixed seeds. Assume the angularly lifted endpoint precisions in this fiber have the common lower real form \(H=\theta W_U+c/\beta\) with constants independent of depth; in particular the angular correction is frozen. No positivity under an arbitrary signed downstream reweight is assumed.

An active edge changes only a bounded number of terminal coarse blocks per active site: the sum of successive dependency radii is \(O(L)\) in fine coordinates. This remains true across native branch switches. Consequently only \(O(|J|)\) terminal blocks of \(Q_L,c_L\) change. Each normalized average row \(v\) has \(\|v\|_2\le C\), \(\|v\|_1\le CL^2\) and entry size \(O(L^{-2})\) in dimension four. Scalar heat domination and the finite-volume zero-mode allowance give
\[
 \langle v,e^{-t\theta W_U}v\rangle
 \le C\min\{1,L^4[(1+t)^{-2}+V^{-1}]\},
 \qquad
 \langle v,H^{-1}v\rangle\le C(L^2+\beta L^4/V).
\]
For the second inequality split at \(L^2\) and include \(e^{-ct/\beta}\).

The two endpoints \(A_0,A_1\) have the same fine part and differ by \(L^{-1}(Q_1^\mathsf{T}c_1^{-1}Q_1-Q_0^\mathsf{T}c_0^{-1}Q_0)\), with the common number of spin and color rows per terminal block and uniformly bounded \(c_i^{-1}\). In the \(H^{-1/2}\)-sandwich this perturbation has rank \(O(|J|)\) and norm \(C|J|(L+\beta L^3/V)\). Since \(\|H^{1/2} A_i^{-1} H^{1/2}\|\le1\), the rank determinant lemma bounds the determinant ratio by the corresponding power of \(1+C|J|(L+\beta L^3/V)\). Reverse the endpoints for the lower bound. The positive Pfaffian is the oriented square root, and the ratio of exact contact factors has logarithm \(O(|J|)\) by the block support and uniform spectrum. For fixed \(|J|\) the global log-likelihood oscillation is therefore
\[
 D_d \le C_{|J|}\log(2+L+\beta L^3/V).
\]
This is a polynomial cost even through arbitrary eligibility changes, not an exponent proportional to the fine-cell volume.

For the accompanying clean-ball estimate take \(R\) the sum of active noise chords; primitive expectation satisfies \(\mathbb E_0e^{ckR^2}\le C\). Put \(\ell=\log(l/l(I))\); assume its clean-ball Lipschitz bound \(|\ell|\le L_d R\) for \(R\le r_d\). Let the compensated \(\Delta\) obey \(\|\Delta\|\le A_d(R+k^{-1/2})\) there and \(\|\Delta\|\le M_d\) globally. Suppose the full Schur difference from the identity-noise anchor \(S_0\) is bounded by \(E_{\rm dist}T_d R\) inside the ball and \(E_{\rm dist}B_d\) globally (the common exponential distance factor can be dropped if unavailable). Jensen on the clean ball bounds \(\mathbb E_0e^\ell\) below by \(\tfrac12e^{-CL_d/\sqrt k}\) once \(kr_d^2\) exceeds a fixed constant. For the actual positive normalized angular law \(\nu\), the split then gives
\[
 \|\mathbb E_\nu \Delta(S-S_0)\|
 \le C E_{\rm dist} e^{CL_d/\sqrt k}
 \left[A_dT_d\,k^{-1}e^{CL_d^2/k}
      +M_dB_d e^{D_d-ckr_d^2}\right].
\]
The same estimate in terms of the corresponding squared constants gives tilted \(L^2\) bounds and hence a covariance bound. No uniform global likelihood ratio is required. Even on a bad base the global oscillation and native chord tail imply \(\mathbb E_\nu R^2\le C(1+D_d)/k\) by layer cake; this may be used for globally Lipschitz fixed-degree primitive tests.

For a clean cone, each fixed-size native frame and predictor rule has a uniform local derivative in a rooted axial chart (site gauges can be frozen at the base for these derivatives). The maximum chord perturbation is propagated by \(C^dR\), so \(r_d=c C^{-d}\) retains the clean branch. Telescoping the composed row transports preserves the \(L^{-2}\) entry scale of the derivatives, with an extra geometric factor. The covariance recursion \(c'=I/3+QcQ^\mathsf{T}/3\), using disjoint normalized rows, yields geometric derivative bounds as well. Applying the row heat bound to endpoint and derivative rows in the supported trace therefore permits \(L_d\le C^d(1+L+\beta L^3/V)\) after changing \(C\). With \(k\gtrsim\beta\), a sufficiently small \(d\le\eta\log\log N\) makes \(L_d/\sqrt k\) small and the clean tail beats the polynomial branch cost. This remains conditional on the common angular lower form at that depth and the clean base; it neither transfers signed normalization uniformly in depth nor reaches the actual tuned pole.
