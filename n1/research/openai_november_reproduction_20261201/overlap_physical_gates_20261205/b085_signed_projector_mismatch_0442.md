# B08.5 research: signed protector mismatch without separate inverse moments

2026-12-11 04:42 UTC. Exact endpoint identity on the actual \(A_0,A_1\) histories in the same frame; an alternative to bounding the two positive leakage terms separately. This does not prove the required native cancellation or change the score.

Use the 03:12 notation \(P_i=\mathbf 1_{\{0\}}(A_i)\) and \(G_i(s)=Q_i(A_i^2+s^2I)^{-1}Q_i\), \(Q_i=I-P_i\). Set \(K=(P_1-P_0)^2\). It is positive, commutes with both protected projections, and \(Q_iKQ_i=Q_iP_jQ_i\) for \(j\ne i\). Consequently
\[
 L_{1\gets0}(s)-L_{0\gets1}(s)=\operatorname{Tr}K[G_1(s)-G_0(s)].
\]
This identity keeps the signed leakage in the original two-endpoint contrast and avoids naked massless inverses in this part of the formula. Define the two positive finite measures \(\sigma_i(B)=\operatorname{Tr}K\,\mathbf 1_{B}(|A_i|)\) for \(B\subset(0,1]\). Their total masses are \(q_j-\operatorname{Tr}P_0P_1\), so fixed equal nullities give \(\sigma_1-\sigma_0\) total mass zero. Equal ranks alone do not make the signed measures equal.

For common rank one can also read \(K\) in principal-angle pairs: on each two-plane the two normalized complementary components have the same weight \(\sin^2\theta\); the two spectral measures are thus compared with the same physical angle weights. Angles \(\pi/2\) are included by orthogonal pairing; angle zero contributes nothing. The statement does not identify the spectra on these complementary components.

Let \(D(t)=(\sigma_1-\sigma_0)((0,t])\), and let \(\alpha,\gamma\) be the two physical mass coordinates with \(0<\alpha<\gamma\le1\). The leakage term in the original real log contrast is exactly
\[
 \Delta F_{\mathrm{leak}}=
 -\tfrac14\int_{(0,1]}\log\!\frac{\lambda^2+\gamma^2}{\lambda^2+\alpha^2}\,
        d(\sigma_1-\sigma_0)(\lambda).
\]
This follows by integrating the resolvent difference from 03:12. On equal rank histories the upper integration by parts boundary is zero. The derivative of the log kernel has size at most \(2\gamma^2/[t(t^2+\gamma^2)]\). Thus if the original joint law supplies
\[
 \mathbb E|D(t)|\le C_N t^\eta,\qquad 0<t\le1,\quad0<\eta<2 ,
\]
then \(\mathbb E|\Delta F_{\rm leak}|\le C_\eta C_N\gamma^\eta\), uniformly as \(\alpha\downarrow0\). The estimate follows by splitting the Stieltjes integration by parts at \(t=\gamma\). If the application only needs the signed mean, it is sufficient to bound \(|\mathbb E D(t)|\) with any original signed weight included in that expectation and with integrability checked. Neither comparison implies a positive ratio of partition functions. If ranks differ retain the upper boundary proportional to \(h(1)(q_0-q_1)\), and retain the separate explicit rank logarithm of the full contrast.

The \(\eta>0\) signed criterion is weaker in its required endpoint exponent than an estimate of each separate leakage via \(\operatorname{Tr}\Xi G_i(A_i^+)^2\). It can coexist with divergent separate inverse moments. It is not implied by a small overlap-index difference or by the sign-kernel gap. A usable next step is a native estimate of the signed cumulative marked mismatch, not of \(\mathbb E\operatorname{rank}P_i\) alone. Rational diagnostic: 384 finite exact traces with varied nullities, rational rotating frames and nonzero hard spectra; verified the projector-mismatch identity, including unequal ranks.
