# C15: native stationary current bound for every temporal filter

Keep the same true all-good positive physical terminal Pfaffian/Wilson–Haar law, with its original AP fermions, fixed full-mixed width, and canonical \(\beta=4\log N\). Use the exact rate-one-per-link heat bath, run at stationarity. Fictitious Markov time s is not the lattice's Euclidean time. For \(q_x\) choose the fine overlap index density, embedded terminal gauge density, or their difference, in the original trace normalization. An actual admitted one-link update \(U\to V\) gives the exact increment
\[
 q(V)-q(U)=\operatorname{div}a(U,V),
 \qquad a_e(V,U)=-a_e(U,V)
\]
with routed bond current a. Indeed integrate the exact projection commutator of the fine sign projection or full-mixed terminal projection along the actual one-link conditioned geodesic, and route each antisymmetric spatial-temporal site pair once along a fixed oriented nearest-bond path. At the fixed hard fiber the quaternion geodesic is in an open hemisphere and unique; reversing the gauge update reverses its path and derivative, but leaves the deterministic site-pair routes fixed. Thus the routed increment is *exactly* antisymmetric on every forward and reverse update. This does not connect different overlap-index sectors.

For a link \(\ell\), let \(V\) be its true conditional resample at stationary U. The full-collar thermal update proof gives, after routing, 
\[
 \|a^\ell_e(U,V)\|_{L^2(\mu K_\ell)}\le
 C(1+\beta)^{-1}e^{-c d(e,\ell)} .
\]
The original proof uses true hard-fiber second/fourth moments, the true plaquette action mean, and vanishing flat color trace in the actual differentiated projection, so neither the gauge law nor the update is replaced. The length-polynomial routing multiplicity is absorbed in the exponential. In particular for every deterministic complex bond test h,
\[
 \sum_\ell\mathbb E_{\mu K_\ell}
       \left|\sum_e h_e a^\ell_e\right|^2
 \le C(1+\beta)^{-2}\sum_e|h_e|^2. \tag{1}
\]
This follows by Minkowski at each \(\ell\) and the Schur test on the exponential kernel. This is a uniform operator bound on the stationary current jump bracket, with no assumption of spatial or temporal decorrelation.

## Forward/reverse martingale cancellation

Write \(\mathcal J_e(s)\) for the sum of the actual bond increments at jumps through fictitious time s, and \(b_e(U)=\sum_\ell \mathbb E[a_e^\ell(U,V)\mid U]\) for its drift. For arbitrary deterministic square-integrable time/bond tests \(h_e(s)\) on \([0,T]\), the uniform true-law estimate is
\[
 \mathbb E\left|\sum_e\int_0^T h_e(s)\,d\mathcal J_e(s)\right|^2
 \le C(1+\beta)^{-2}\int_0^T\sum_e|h_e(s)|^2\,ds. \tag{2}
\]
Prove first for bounded step tests, then extend in \(L^2\). Write \(Y\) for the integral and \(B=\sum_e\int h_e(s)b_e(U_s)\,ds\) for its drift. \(M=Y-B\) is a compensated martingale terminal value, with second moment bounded by (1) integrated in s. By Gibbs reversibility, the stationary time-reversed path has the same transition kernels; reverse the deterministic test (\(\widetilde h(s)=h(T-s)\)). Antisymmetry of the same physical increment gives reverse integral \(-Y\), while the drift integral becomes the same \(B\). The reverse compensated martingale is therefore \(\widetilde M=-Y-B\), with the same bound. Hence \(Y=(M-\widetilde M)/2\), and the convex square-norm inequality proves (2). It does not require independence of these two martingales or decorrelation of the drift. The argument is valid for the full original equilibrium law even if the dynamics is reducible; no toron or sector ergodicity is assumed.

For a deterministic time-dependent site test \(f_s\), apply (2) to \(h_e(s)=\nabla_e f_s\) with the appropriate divergence sign to obtain the full space-time estimate for \(\int \sum_x f_s(x)\,dq_x(s)\) with \(C(1+\beta)^{-2}\int\sum_e|\nabla_e f_s|^2\,ds\) on its right. The integral means pairing with jumps of q only, not differentiating the time dependence of f. Unlike the interval-only bound, this holds with no support-length growth beyond the temporal \(L^2\) norm, for arbitrary oscillating or overlapping spatial/temporal filters and all time horizons.

## Dynamic susceptibility and its exact limitation

For periodic lattice momentum k, use the normalized \(a_k=\widehat q(k)/\sqrt V\), centered in the actual law, and \(\lambda(k)=4\sum_i\sin^2(k_i/2)\). The exact reversible generator \(L=-\mathcal L_{\rm HB}\ge0\) has spectral measure \(\mu_k\) for \(a_k\) with \(\int r\,\mu_k(dr)=\mathcal E(a_k)\le C(1+\beta)^{-2}\lambda(k)\); the latter is also the \(\ell^2\) gradient bound of the actual thermal update. The stationary fictitious-time covariance has a possible atom \(\mu_k(\{0\})\) at frequency zero, and its density away from zero is, using the spectral-measure convention \(C(t)=\int e^{it\omega}\,d\nu(\omega)\),
\[
 S_q(k,\omega)=\frac1\pi
     \int_{r>0}\frac{r}{r^2+\omega^2}\,\mu_k(dr),\qquad
 \omega^2 S_q(k,\omega)\le C(1+\beta)^{-2}\lambda(k).
\]
This is a pointwise joint momentum/frequency statement on the same physical law; it independently follows from the single-mode temporal test in (2). For example, total spectral mass in \(|\omega|\ge\Omega>0\) is at most \(C(1+\beta)^{-2}\lambda(k)/\Omega\). Equivalently, for any smooth temporal test g of compact support with zero integral, the \(L^2\) pairing of \(g\) against \(a_k(s)\) is bounded by \(C(1+\beta)^{-2}\lambda(k)\) times the squared \(L^2\) norm of the compactly supported primitive of g, by jump integration by parts. Exact conserved quantities are in the \(\omega=0\) atom and are not controlled by this estimate. The spatial zero mode of either endpoint density is exactly overlap-index-conserved and the difference has zero spatial sum even before any trajectory average. Additional toron/sector constraints, if present, must be checked in the generator's invariant algebra; no assertion is made about their relaxation. In particular the spectral weight near zero can still fail a cutoff-uniform *static* susceptibility bound, and no ambient C15 or score claim follows.
