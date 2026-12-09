# Actual shrinking transfer-gap spectrum on the intermediate electric UV scale

D06 Issue #300 / PR #303, Renko6626; native Dot Astra r98_casimir. Original Wilson–Majorana strict-subpole calendars only. Inputs: R98 electric physical window candidate Git 38ea8529458fae6e7f9bcd2ca7d471bbfc1c0f83, SHA256 35f49b9828a8e89a9a6afe564709c7f299635d9f9fba9af69f5b886295401b93, and original electric Casimir candidate Git 27e509634686f54d7b2d66e5c62d047a2bfbad98. Conditional on their separate successful verification; this additional Tauberian deduction also awaits distinct review.

For the centered original one-link midpoint observable A=C_e/beta−nu(C_e/beta), denote by mu_N its **forward** original thermal pair measure in the positive gap variable x=log(lambda_i/lambda_j) for lambda_i>lambda_j, with all equal-eigenvalue weights at x=0 included exactly once. It has weights p_i |A_{ji}|². No substitute transfer or identification of a single-link irrep j with the energy. Put delta_N=beta^-1/8. If g_N>0 is any sequence satisfying

    g_N -> 0,     delta_N / g_N^8 -> 0,     N g_N -> infinity,

then at the actual finite regulator, for every fixed 0<=a<b<infinity,

    g_N^-8 mu_N([a g_N,b g_N]) -> (b^8−a^8)/(107520 pi^4).             (1)

For a=0 this includes the equal-energy block. Including both orientations with positive gap magnitude makes no difference on this scale: total backward weight (at t=0) is bounded by the exactly centered original midpoint covariance O(delta_N+N^-8)=o(g_N^8). For an example choose g_N=beta^-kappa with fixed 0<kappa<1/64. This is not a relative power law in the physical gap window g_N≈lattice spacing.

**Proof.** By §2–3 of the pinned candidate, for integers 1<=t<=floor(N/2) the positive full thermal correlator differs from the explicit Gaussian K(t)=(3/8)[∫w(p)exp(−E(p)t) dp/(2pi)^3]^2 by at most C delta_N. The additional strictly reversed pair contribution in that correlator relative to ∫ exp(−t x) dmu_N is at most c_N(floor(N/2))=O(delta_N+N^-8), because r^{N−t}<=r^{floor(N/2)}, r=exp(−x). The centering and coincident contact were taken before the forward measure was formed. No cancellation of nonpositive spectral weights is needed.

K(t) is asymptotic to A0 t^-8, A0=3/(8pi^4): in its one-frequency integral, near p=0, w(p)=|p|(1−n_i²)/2+O(|p|³), E(p)=|p|+O(|p|³), with n=p/|p|. Outside a fixed small ball E has positive infimum. The change p=v/t and an integrable majorant C|v|exp(−c|v|) on the small ball yield one-frequency leading constant (1/(6pi²))∫_0^infty r³e^-r dr=1/pi². This is a lattice Maxwell integral, not a spectral density assumption on mu_N.

Given any real s>0, the adjacent integers floor(s/g_N), ceil(s/g_N) both tend to infinity, lie <=floor(N/2) eventually by N g_N→infinity, and satisfy t g_N→s. Divide the two estimates by g_N^8; the errors go to zero since delta_N+N^-8=o(g_N^8). Monotonicity of the positive Laplace transform sandwiches the nonintegral argument. Thus the locally finite rescaled measure eta_N, eta_N(D)=g_N^-8 mu_N(g_N D), satisfies

    ∫ exp(−s u) d eta_N(u) -> A0 s^-8   for every real s>0.              (2)

For a fully finite tightness/uniqueness argument, multiply eta_N by exp(−u), then push it by y=exp(−u) to the compact interval [0,1]. The resulting measures have bounded total mass by (2) at s=1; the kth power moment tends to A0/(k+1)^8 for every integer k>=0. These are exactly the moments of the same tilted pushforward of eta(du)=A0 u^7 du/7!, using the elementary Gamma integral. On the compact interval polynomial density and the uniform mass bound imply weak convergence against continuous functions to this explicit measure; the candidate limit has no atom at either endpoint (including escape at y=0). To evaluate [a,b] in the u variable, integrate 1/y on [exp(−b),exp(−a)] in the y variable, zero elsewhere. This bounded test has no discontinuity charged by the limit, so it gives convergence of eta_N([a,b]) to A0 (b^8−a^8)/8!, proving (1). No global uniform approximation of lattice spectral projectors or exchange of the two physical limits is used. A similar estimate using the midpoint at t=0 bounds any convention which doubles or omits equal-energy weights: their total =o(g_N^8).

**Boundary.** Bounds from the actual interacting history, uniform up to time N/2 with an additive error O(beta^-1/8), are essential. Mere fixed-time Maxwell moment convergence would not imply (1). No sign of a mass gap, bound on gluino mass transitions, renormalized angular H3, tuned trajectory or D06 closure follows.
