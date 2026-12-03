# Uniform low-band curvature variance at fixed compact toron

Use the [same compact flat-toron charge sectors](RG_COMPACT_TORON_HIGH_BAND_LOCALIZER.md), with \(q_\mu=e^{ip_\mu}-1\) and \(\lambda=\sum_\mu |q_\mu|^2\). On co-closed nonzero modes the Gaussian potential has covariance \((\beta\lambda)^{-1}\), and the curl \(q\wedge a\) has covariance \(\beta^{-1}\) times the projection onto \(\operatorname{im}(q\wedge)\), of rank three. Exact harmonic modes contribute no curl. Hence per charge and lattice site the retained low curl variance of the sharp band is \(3N_\tau/(\beta N^4)\), where \(N_\tau=\#\{p:0<\lambda\le\tau^2\}\). For a single component \(\mu,\nu\) use \((|q_\mu|^2+|q_\nu|^2)/\lambda\) rather than the trace three.

Uniformly in the compact toron, \(N_\tau\le C(N\tau+1)^4\) and, for \(N^{-1}\ll\tau\ll1\),
\[
 N_\tau/N^4=\tau^4/(32\pi^2)+O(\tau^6+\tau^3/N+N^{-4}).
\]
Indeed \(\lambda=|p|^2+O(|p|^4)\) near zero and translates of mesh cubes compare the count with the corresponding Euclidean ball up to an \(O(1/N)\) collar. Its volume in Brillouin units is \(\tau^4/(32\pi^2)\). Removing a harmonic costs at most \(N^{-4}\) per charge. The single-component leading count gets a factor \(1/2\) by averaging its two-axis fraction in four dimensions; its angular derivative is \(O(1/|p|)\), giving the same mesh collar size after summation.

There is also an exact smooth-response alternative. For the coherent covariant box **average** \(F_L=\prod_\mu L^{-1}\sum_{s=0}^{L-1}T_\mu^s\), \(1\le L\le N\), discrete character orthogonality gives \(N^{-4}\sum_p|F_L(p)|^2=L^{-4}\) independently of the holonomy shift, because off-diagonal \(s,s'\) differences are not multiples of \(N\). Thus the per-site, per-charge variance of the filtered full curl is exactly \(3(L^{-4}-n_{\rm harm}/N^4)/\beta\). It is the filtered actual curl of the same history, not independent low-noise replacement. The potential variance \(\lambda^{-1}\) can still blow up near a soft nonzero toron mode; retaining it explicitly is essential.
