# Native B02: Gaussian soft filter on the original AP history

The rational soft filter has a direct heat-kernel alternative. The key input is operator locality and self-adjointness of \(A=D_m^\dagger D_m\), rather than a thermal gap. The same gauge history and original positive mass \(m=c_*/N\) are retained throughout.

For any scalar lattice distance \(d\) from the source set, put \(A_a=e^{ad}Ae^{-ad}\). Since \(A\) is Hermitian, the Hermitian part of \(A_a-A\) has entries
\[
 A(x,y)\big(\cosh(a[d(x)-d(y)])-1\big).
\]
The uniform off-diagonal exponential bound on \(A\), the Lipschitz distance, and Schur's row/column estimate therefore give \(\Re A_a\succeq A-Ca^2 I\) for \(0\le a\le a_0\). The conjugated heat semigroup has operator norm at most \(e^{C a^2 u}\) by the derivative of its squared norm. Also \(\|e^{ad}D_m^\dagger e^{-ad}\|\le C\). This argument uses the true AP torus metric and both cuts.

Set \(G=D_m^{-1}\), \(B_t=e^{-tA}\). Exact normal functional calculus gives \(G(1-B_t)=D_m^\dagger\int_0^t e^{-uA}\,du\). For any two true source sets separated by distance \(d_0\ge\delta N\), with projectors \(L_1,L_2\), conjugate the integral using distance from \(L_2\):
\[
 \|L_1 G(1-B_t)L_2\|
 \le C t \exp(-a d_0+C a^2t).
\]
For the regime \(t\ge d_0/(2Ca_0)\), choose \(a=d_0/(2Ct)\); this gives \(C t\exp(-d_0^2/(4Ct))\). Keep the usual local halo weights by truncating at a fixed fraction of the separation, with exponentially small error. If \(\Pi_\tau=\mathbf1_{\{\sqrt A\le\tau\}}\), the remaining exact high-spectral error obeys
\[
 \|G(1-\Pi_\tau) B_t\|\le \tau^{-1}e^{-t\tau^2}.
\]
Consequently the physically separated block can be replaced by \(L_1G\Pi_\tau B_tL_2\) to arbitrary inverse-power precision with \(t=c_{\delta,J}N^2/\log N\) and \(\tau=C_{\delta,J}\log N/N\). More generally taking \(t=c_\delta N^2/q\) and \(\tau=C_\delta q/N\) for \(1\ll q\ll N\) yields exponential-in-\(q\) accuracy up to polynomial prefactors. The retained factor \(B_t\) is the Gaussian for the *actual singular values*, not a projector set to one on the whole band.

There is also an exact exterior-metric reduction. For the exterior \(Q\), \(P=1-Q\), write \(R_Q=(I_Q+m Q A^{-1}Q)/(1+m)\). Let \(V=QG\Pi_\tau\), \(X=V^\dagger V\), and let the native nonnegative deep source multiplier be \(\mathcal R=P\mathcal RP\). Since \(R_Q\succeq(I_Q+mVV^\dagger)/(1+m)\), the physically separated squared exterior HS norm is bounded by
\[
 (1+m)\operatorname{Tr}\!\left[
  \mathcal R B_t X(I+mX)^{-1}B_t
 \right]+O_J(N^{-J}).
\]
Here one uses \(V^\dagger(I+mVV^\dagger)^{-1}V=X(I+mX)^{-1}\); the operator ordering retains interference inside the native low spectral subspace. This tests the two actual source overlaps without any unmarked deleted-Pfaffian normalization. The positive mixed two-cut HS norm uses the same filtered block with the two original multipliers. Bounds on their native expectations at the ordinary smooth Ward scale are still needed. No gate or score change follows.
