# C15: same-law infrared heat smoothing and sharpness of current-only control

The exact all-good terminal transgression in draft #268 at 21620ce4b622e17c2b10a485f6a5f0777ffcbfbd gives the embedded terminal density minus the fine index density as the divergence of an antisymmetric pair current. Use the actual AP fermions, but the gauge-invariant diagonal density and current are periodic. Subtract the free current (zero divergence), then center in the actual all-good law. The pair current \(j_{xy}\) remains antisymmetric and obeys \(\|j_{xy}\|_{L^2}\le C e^{-c d(x,y)}(\beta^{-1/2}+e^{-cN})\).

Route each unordered pair once along a fixed choice of shortest coordinate path and add its oriented current to each bond in that path. The divergence at endpoints is \(d_x=\widetilde m_x-q_x\), centered. The number of path endpoint pairs with length r through a fixed bond is bounded by \(C(1+r)^8\), since both endpoints must lie within r of that bond. Minkowski gives \(\sup_e \mathbb E|J_e|^2\le C(\beta^{-1}+e^{-cN})\) without independence. Constants may depend on fixed full width. For \(V=N^4\), Fourier transform unnormalized, \(S_d(k)=V^{-1}\mathbb E|\widehat d(k)|^2\), \(\lambda(k)=4\sum_i\sin^2(k_i/2)\), the divergence identity has phase multipliers \(1-e^{-ik_i}\). The Cauchy–Schwarz and Parseval inequalities give
\[
 \frac1V\sum_{k\ne0}\frac{S_d(k)}{\lambda(k)}
 \le \frac{1}{V}\sum_{e}\mathbb E|J_e|^2
 \le C(\beta^{-1}+e^{-cN}).
\]
The k=0 identity holds separately on every physical configuration before averaging. In particular \(\frac1V\sum_{0<\lambda\le\kappa^2}S_d(k)\le C\kappa^2(\beta^{-1}+e^{-cN})\), and this is a per-volume sum, not an average over modes in a shrinking band.

For the standard gauge-periodic lattice heat semigroup \(P_s\),
\[
 \frac1V\mathbb E\|P_s d\|_{\ell^2}^2
 \le \sup_{0<\lambda\le16}\lambda e^{-2s\lambda}
       \frac1V\sum_{k\ne0}\frac{S_d(k)}{\lambda(k)}
 \le \frac{C}{1+s}(\beta^{-1}+e^{-cN}).
\]
By the reverse triangle inequality in \(\ell^2(L^2(\mu_{\rm all-good}))\), the two centered widths’ heat-smoothed root mean squares per volume, including their common zero mode, differ by at most \(C(\beta^{-1/2}+e^{-cN})/(1+s)^{1/2}\). At a mesoscopic smoothing length \(R=\sqrt{s}\) this makes the transgression error at most \(C/(R\sqrt\beta)\), plus the exponential term. The same statement works for any Fourier multiplier with known \(\sup \lambda|\mathsf M(k)|^2\). No assumption on translational covariance or current mixing is used.

Current moment bounds alone cannot be upgraded to pointwise susceptibility, even with joint stationarity and the stronger L1 thermal bound. For an abstract periodic stationary model take independent \(B\) Bernoulli of probability \(\beta^{-1}\) and circular uniform phase \(\Phi\); take \(J_1(x)=B\cos(k\cdot x+\Phi)\) with \(k=(2\pi r/N)e_1\ne 0\) and \(2k\ne0\) on the torus, other bond directions zero. These are already nearest-neighbor pair currents with the necessary antisymmetric orientation. They satisfy deterministic boundedness, \(\|J_e\|_1\le \beta^{-1}\), \(\|J_e\|_2\le\beta^{-1/2}\), and their divergence has exact zero mode. Direct Fourier calculation gives
\[
 S_{\operatorname{div}J}(\pm k)=\frac{V\,\lambda(k)}{4\beta},
\]
and all other modes vanish. The per-volume band-weight estimate is attained up to constants when \(\lambda(k)\asymp\kappa^2\); a single-mode bound loses a volume factor. One may even dominate \(|J_e|\) pointwise by a bounded local-energy proxy equal to \(B\), with mean \(\beta^{-1}\). This illustrates logically why the available estimates alone do not bound pointwise susceptibility. It is not a counterexample to the original Gibbs law, in which the shared fine topological susceptibility still requires separate control. No statement of collar prevalence, ambient C15 closure, or score gain.
