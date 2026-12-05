# Full same-bond Pfaffian transport does not transport a separated physical current

This is a real conditional statement at the original isotropic Wilson–Majorana action and fixed physical coupling \(\beta_N=4\log N\). It upgrades the exact compact same-spatial-bond heavy-to-light relative-Pfaffian theorem (research commit 12bee7aa52b713a8941ecf370f8eadb0f072b57d) to a uniform bound on the original separated source. The absence of a Pfaffian zero is not a proxy for the presence of a physical wave. No arbitrary Gaussian replacement, source-clock change, or altered signed normalization is involved.

## Weighted AP inverse on the whole compact chain

Let even \(N\ge36\) with \(3\mid N\); use the same compressed active spatial bond at any time levels, with every other adjoint link identity. Allow the complete compact fundamental group choices on the active chain. For \(m\ge-1/2\) and \(m\ne0\), put \(\mu=\min(|m|,1/2)\) and \(\lambda=\mu/16384\). The true free AP Wilson inverse \(G_0=D_0^{-1}\) has norm at most \(1/\mu\). Fix a set of source temporal levels \(S\), and multiply each time slice by \(W_t=\exp(\lambda\,d_{\rm AP}(t,S))\), where the distance is on the periodic underlying clock graph; the seam sign remains AP. Spatial hops commute with \(W\), and only two time shifts change. Across each temporal edge the \(W\)-ratio lies in \([e^{-\lambda},e^\lambda]\), also at the AP seam. Thus \(E=WD_0W^{-1}-D_0\) satisfies \(\|E\|\le2(e^\lambda-1)\le4\lambda\). The weights are bounded at each finite \(N\); no infinite-volume analytic continuation is used.

Spatial Fourier still diagonalizes \(D_0\) and \(E\). Put \(s_p=\min_{t\mathrm{\ AP}}\sigma_{\min}(D_0(p,t))\). For each spatial mode \(p\), the selected mode time operator satisfies
\[
 \|W G_{0,p}W^{-1}\|\le 2/s_p,\qquad
 \|WG_{0,p}W^{-1}-G_{0,p}\|\le 8\lambda/s_p^2 .
\]
These are the true \(\ell^2\) time norms: inversion is a Neumann estimate in the first identity and a resolvent difference in the second. Importantly, the AP minimizer in \(s_p\) is the same for all \(p\). In the exact free singular square \(m^2+2(m+1)(H+h_0)+2(T+h_0H)\), the \(h_0=1-\cos t\) coefficient is positive for \(m\ge-1/2\), so the same smallest AP \(|t|=\pi/N\) realizes every \(s_p\). Therefore the existing exact single-bond mean bound applies in the needed order: \(N^{-3}\sum_p s_p^{-2}<2\). It is not an invalid exchange of a supremum with a spatial average.

Write \(D_U=D_0+X B_UY\) using the original complementary Wilson endpoint projectors; \(Y G_0 X=H_m\). The local endpoint maps \(X,Y\) are contractions with unitary spatial Fourier symbols once phases are included, and commute through time multiplication. Restrictions to active times decrease their norms. The spin-color multiplication \(B_U\) commutes through \(W\), with \(\|B_U\|\le2\) for every compact fundamental link. Thus \(H_m^\lambda=Y WG_0W^{-1}X\) has
\[
 \|H_m^\lambda-H_m\|<16\lambda,\quad
 \|H_m^\lambda\|<249/500+1/2048<0.499 .
\]
The numeric comparison uses \(\lambda\le1/32768\). The exact compact-chain weighted Schur elimination gives
\[
 WG_UW^{-1}= WG_0W^{-1}
  - WG_0W^{-1} X B_U
  (I+H_m^\lambda B_U)^{-1}Y WG_0W^{-1},
 \qquad \|WG_U W^{-1}\|\le C\mu^{-2}.
\]
Here input and output \(W\)'s are understood on their corresponding site or endpoint spaces. All time levels and both AP arcs are present; no support smallness or radius restriction was introduced. This is stronger than a weighted bound on the free reference fermion alone.

## Actual same-mark heavy-to-log-pole obstruction and response

Let \(J_0(U),J_1(U)\) be the original two gauge-invariant linear clover–gluino marks at separated temporal slabs, with the original charge conjugation, phases and Fourier smearing where required. Their coefficients may depend on \(U\), and their norms may grow at most polynomially in \(N\) after any specified polynomial physical normalization. Keep their definitions, positions and weights fixed across masses. They can include the exact pair of ordinary/staggered spatial Fourier labels and both linear polarizations. If support slabs are separated by periodic distance \(d\), take \(S\) to contain the source slab. At separated points exact Majorana source differentiation of the full original single-field Pfaffian gives the two-mark contraction by \(G_U\) (no coincident linear-source contact). The fixed charge conjugation matrix is norm bounded. Therefore, configuration by configuration,
\[
 |\mathcal J(U,m)|\le C\|J_0(U)\|\,\|J_1(U)\|\mu^{-2} e^{-\mu d/16384}.
\]
The inequality also holds for the real part and for differing spatial momenta, so a midpoint or \(N/3\) diagnostic at any fixed continuum momentum is covered.

At each mass from heavy to prescribed log-pole, average this inequality with the complete compact conditional positive Wilson–Pfaffian law of the same active chain. Its existing orientation theorem holds for every compact configuration and therefore permits applying the pointwise bound after dividing by precisely the full normalization. All Haar links, both center branches, and the complete Pfaffian are retained; there is no subtraction of a favorable reference response. For \(d\ge cN\), the normalized expectation goes to zero faster than every inverse polynomial when \(\mu N/\log N\to\infty\). In particular this holds both at \(m=-1/2\) and on any chosen real log-pole endpoint \(m_N=-b/\beta_N+O(1/N)\) with fixed \(b>0\), uniformly along that whole same-chart mass segment avoiding zero. Smooth vacuum-weight transport across this interval does not give a physical wave or a nonzero odd source. Scalar ratios of two such exponentially disappearing rows can still diagnose rates, but are not an attained nonzero physical normalization.

One can also differentiate with the same source left fixed. The exact selected \(\partial_mG_U=-G_U^2\) satisfies the same exponential bound with \(\mu^{-4}\) after that one time-weight conjugation; no two independent histories are introduced. Under the full normalized law,
\[
 \partial_m\mathbb E_{m,\beta}\mathcal J
 =\mathbb E_{m,\beta}\partial_m\mathcal J+
 \operatorname{Cov}_{m,\beta}\big(\mathcal J,\tfrac12\operatorname{Tr}[(I+H_mB_U)^{-1}H_m'B_U]\big).
\]
The extensive free log-Pf derivative is an exact scalar and cancels from the displayed covariance. By the existing trace/HS cancellation, the remaining score is \(O(Q)\), \(Q=\sum_t |v_t|^2\le N\). Its covariance contribution is at most \(C N\) times the same exponential pointwise bound. Likewise the score for \(\partial_\beta\) only involves actual changed plaquettes after its free/static constant cancels, so is \(O(N)\) on the chain. Thus the actual gauge-coupling derivative and bare-mass derivative of this same current are also superpolynomially small on the segment (allowing any fixed polynomial prefactor). Source-dependent contact terms of a different observable were not thrown away by this identity.

## Growing positively oriented sparse arrays

The conclusion is not limited to a single isolated defect chain. Choose a lower floor \(\mu_* \in(0,1/2]\) for the whole real massive segment and let array bond origins be separated as in the same commit:
\[
 R\ge \frac{24}{\mu_*}\log(10^{10}/\mu_*),\quad R\le N/4.
\]
Fix the same array while transporting all \(m\) with \(\min(|m|,1/2)\ge\mu_*\). Put \(\lambda_*=\mu_*/16384\) for time and \(\tau=\mu_*/24\) for an auxiliary scalar spatial Combes–Thomas weight. The sum of changes in the free nearest-neighbor hopping is \(\le12\tau+4\lambda_*<0.501\mu_*\). Their weights commute and preserve the AP seam. The resulting inverse norm is \(\le3/\mu_*\). Undo the spatial weight between separated endpoint sets to bound each off-diagonal weighted bond block by \(3\mu_*^{-1}\exp[-\tau(jR-1)]\) in shell \(j\ge1\); the auxiliary weight is not part of the final observable. The existing shell cardinality bound \(10^4(j+1)^3\), with \(\sum_{j\ge1}(j+1)^3 2^{-(j-1)}=102\), gives maximum row/column sum \(<6\cdot10^6\mu_*^{-1}e^{-\tau R}\le0.0006\). The diagonal blocks have the same inequality \(<249/500+1/2048\) as the one-bond case; together they give \(\|H_m^{\lambda_*}\|<0.4991\) and hence a volume-independent inverse of \(I+H_m^{\lambda_*}B_U\) for the entire compact array. This works on the exact separated support already shown Pfaffian-positive, including all temporal links of each bond chain. Contractions as above are then \(\le C\mu_*^{-2}e^{-\mu_*d/16384}\). A derivative covariance may also be bounded directly by the finite compressed rank times the uniform massive resolvent; this is polynomial in volume and does not compete with the exponential. With \(\mu_*\asymp1/\log N\) and separation \(O(\log N\log\log N)\), many bonds can genuinely grow at every \(N\).

This result fixes the scope of a same-history X2 construction. At \(\beta_N=4\log N\), a compatible chart at a log-pole bare mass must exhibit a new macroscopic spectral band with physical source overlap; a uniformly invertible sparse compact defect bath of the above kind cannot create it. This is necessary within this family, not a proof that the ambient theory requires another bare counterterm. It does not forbid a coherent exterior whose own low band comes to scale \(1/N\), an interacting bulk with extensive defect density, or an actual mass trajectory near \(O(1/N)\) where the estimate no longer suppresses the current. The particular normalization ratio and a stable Pfaffian cannot substitute for the missing propagated norm. No ambient score credit.

The separate exact replay `check_Wilson_same_bond_heavy_logpole_separated_source_obstruction.mjs` passed 395,717 modular and rational assertions, with one singular modular fixture skipped. It verifies both AP seam orientations, complete directed Wilson link compression, commuting time weights, exact weighted inverse and difference identities on reduced spatial fixtures, plus the independent rational one-bond/array margins. The analytic sum bound above, not the reduced fixture, supplies all-volume control for the physical four-dimensional lattice.
