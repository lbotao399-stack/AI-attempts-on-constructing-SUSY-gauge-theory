# Native AP Polyakov bridge: low-degree square-root likelihood and exact thermal Hellinger pressure

On k pairwise nonadjacent spatial columns, conditional on the exterior E, use the independent Wilson link law G_E on each full temporal path. This only serves as a reference. Keep \(\omega=1_{\mathcal E}p_W\operatorname{Tr}W_-\) exactly (assume nonnegative on the physical shell), \(Z(E)=\mathbb E_{G_E}\omega\), and original exterior law \(dP_E=Z(E)dG(E)/G(\omega)\). At \(Z(E)>0\), let \(h=\sqrt{\omega/Z(E)}\); it has conditional \(L^2(G_E)\) norm 1 even if the raw normalized likelihood has a huge \(L^2\) norm. No division by \(p_W\) takes place.

## Operator bridge bound that treats the nonlinear square

For link \(\ell\) let \(P_\ell\) average its own conditional Wilson law, \(Q_\ell=1-P_\ell\). Use the exact orthogonal Hoeffding degree per column (count of centered coordinates) and let \(\mathcal P_m\) project to degree at most m on **each** selected column. Set \(h_{\rm lo}=\mathcal P_m h\), \(\eta_E=\|h-h_{\rm lo}\|_2^2\). We prove that the endpoint Polyakov law tested against \(|a|^2dG_E\) for **every** \(a=\mathcal P_m a\) has a Haar density bounded by \(C_k\|a\|_2^2\), uniformly in exterior, at the prescribed \(\beta=4\log N,\ N_t\asymp N\), with \(m=\lfloor c_*N_t/(1+\beta)\rfloor\) for sufficiently small absolute \(c_*>0\).

For one site and a nontrivial spin j/2 of dimension d=j+1, let \(T\) be unitary multiplication by the representation matrix of the temporal link (acting on \(L^2(G_E)\) tensored with color for this representation). The conditional mean after stapling orientation is a scalar \(\lambda\) times a unitary; put \(b^2=1-|\lambda|^2\). Then \(\|QTPx\|=b\|Px\|\) for all x. For \(K_z=P+zQ\), \(0<z<1\), direct norm accounting gives
\[
 \|K_z T K_z x\|^2
 =\|x\|^2-(1-z^2)(\|Qx\|^2+\|QT K_zx\|^2).
\]
If \(\|x\|=1\), either \(\|Qx\|\ge b/4\), or \(\|QT K_zx\|\ge b\|Px\|-z\|Qx\|\ge b/2\). Hence the factor norm is \(\le1-c(1-z^2)b^2\). Also \(\|K_z T K_z\|\le|\lambda|+2z+z^2\) by four-block expansion.

Over a column the product multiplication by the ordered representation of its Polyakov loop permits exact factorization of the \(K_z\)-sandwich into single-link sandwiches: every \(K_z\) acts only on one path coordinate and commutes with all other site multiplications, so this does not rearrange any representation matrices. The norm of each inverse total sandwich on the degree-m subspace is at most \(z^{-m}\). Consequently the compressed nontrivial representation norm for the whole column is bounded by
\[
 \varepsilon_j=z^{-2m}\prod_{t=1}^{N_t}\|K_z^{(t)}T^{(t)}K_z^{(t)}\|.
\]
For each nontrivial spin, \(1-|\lambda_t|^2\ge c/(1+\beta)\) uniformly by the elementary Wilson character gap, so \(z=1/2\) gives \(\varepsilon_j\le e^{-c N_t/(1+\beta)}\) after choosing \(c_*\) small. To sum large spin, use \(|\lambda_t|\le C\sqrt{1+\beta}/d\): the character bound by \(1/(d\sin\theta)\) has expectation \(O(\sqrt{1+\kappa}/d)\) under Wilson strength \(\kappa\), by the ratio of the \(\sin\theta\) and \(\sin^2\theta\) radial integrals. For \(d\ge D_0=\lceil64 C\sqrt{1+\beta}\rceil\) choose \(z=C\sqrt{1+\beta}/d\), giving
\[
 \varepsilon_j\le 4^{N_t}z^{N_t-2m}
   \le 2^{-N_t}(D_0/d)^{N_t-2m}
\]
for \(m\le N_t/4\). Thus \(\sum_{j\ge1}d^2\varepsilon_j\le C(1+\beta)^{3/2}e^{-c N_t/(1+\beta)}\), up to adjusting constants for fixed small volumes. Trivial spin has factor 1. On k columns the representation is a tensor product and the compressed norms multiply, so \(\sum_{\mathbf j}d_\mathbf j^2\varepsilon_\mathbf j\) is uniformly bounded by an absolute constant depending on k. Any matrix test of the Fourier coefficient of the true Polyakov pushforward of \(|a|^2dG_E\) is bounded by \(\|a\|_2^2\) times that compressed norm. Absolute Peter--Weyl inversion proves the claimed Haar density bound. In particular there is no high \(L^4\) cost for the possibly signed low-degree square root \(a\).

## Exact native bad part and sufficient pressure

For the k-column slab \(\mathcal S_d\) where all \(|\operatorname{Tr}P_x|/2\le d\) use the triangle inequality directly in \(L^2(G_E)\):
\[
 P(\mathcal S_d\mid E)=\|1_{\mathcal S_d}h\|_2^2
 \le2\|1_{\mathcal S_d}h_{\rm lo}\|_2^2+2\eta_E
 \le C_k d^k+2\eta_E.
\]
No sharp-shell derivative has been taken. The high remainder has the exact influence estimate
\[
 \eta_E\le\frac{1}{m+1}\sum_{\ell\ {\rm selected}}\|Q_\ell h\|_2^2,
\]
because every removed orthogonal tensor component uses at least \(m+1\) centered coordinates in some column. The contribution of one link to the original-exterior integrated right side is literally
\[
 \frac{1}{2G(\omega)}\mathbb E_{U\sim G,\ U'\sim{\rm WilsonHeatBath}_\ell(U)}
          \big(\sqrt{\omega(U)}-\sqrt{\omega(U')}\big)^2 .
\]
This follows by substituting the true exterior probability \(Z(E)dG(E)/G(\omega)\); the conditional replica step is precisely the original Wilson one-link heat bath since the other removed links do not enter its action. Histories that cross the support of the physical shell still enter with their exact zero/nonzero readouts. Invariant sampling of uniform ordered pairwise nonadjacent k-tuples selects each of M spatial columns with probability k/M. Thus the integrated total selected influence is exactly k/M times the full normalized temporal Hellinger heat-bath Dirichlet sum. Denote the latter divided by \(MN_t\) by \(\mathcal D_{\rm time}\).

The average native all-dark probability is at most
\[
 C_k d^k+C k\,\frac{N_t}{m+1}\mathcal D_{\rm time}.
\]
Use k=4 (or any larger fixed k and the same separated dark-majority counting). At the log-shifted physical angular width \(d\asymp(\log N)^{-1/2}\), a true bound \(\mathcal D_{\rm time}=O((\log N)^{-3})\) suffices to recover the original \(O(d^4)\) low-holonomy tail needed for the geometric stencil. More finely it suffices to estimate the actual projected high Hellinger pressure directly, avoiding the factor \(1+\beta\). This is a pointwise-in-width estimate; a bound at one running width does not claim all smaller widths, and dyadic larger thresholds can use monotonicity of \(d^4\). It neither assumes nor proves bounded compressed raw-likelihood Q8, which is a different sufficient route. The required native influence (in particular changes of shell and anchor) remains unproved, and so does the independent curvature return.
