# B02 massless void bounds from finitely many positive masses

Exact finite-cutoff certificate, requiring no adjacent-mass upper bound or massless inversion. Let the physical positive Pfaffian mass polynomial on the original Wilson/collar gauge law be \(Z(m)=\sum_{j\ge0}a_jm^j\), with \(a_j\ge0\) including exact zero-mode saturation. At fixed physical \(m>0\) use \(X=j\) with law \(a_jm^j/Z(m)\). Then \(p_0=\Pr(X=0)=Z(0)/Z(m)\). Alternatively use the neutral physical law and \(X=j/2\) (integer by chiral balance), with \(p_0=Z(0)/Z_{\rm neutral}(m)\); this alternative separately needs neutral weight to transfer to the unrestricted law.

Fix \(0<\rho<1\). The variable \(Y=\rho^X\) takes geometrically spaced values, and \(\mathbb E Y^h=Z(m\rho^h)/Z(m)\) for the unrestricted law. In the neutral half-count convention use \(m\rho^{h/2}\) and restrict both partitions to neutral. Define
\[
 P_K(y)=\prod_{\ell=1}^{K}\frac{y-\rho^\ell}{1-\rho^\ell},
 \qquad
 \epsilon_K=\frac{\rho^{K(K+1)/2}}{\prod_{\ell=1}^{K}(1-\rho^\ell)}.
\]
Then \(P_K(1)=1\), it vanishes identically on the first \(K\) nonzero values of \(X\), and for \(X>K\) it has sign \((-1)^K\) and absolute value at most \(\epsilon_K\). These assertions follow directly by comparing each factor \(0\le \rho^\ell-\rho^X\le \rho^\ell\). Put \(E_K=\mathbb E P_K(Y)\) using only the \(K+1\) original positive-mass ratios. For odd \(K\),
\[
 E_K\le p_0\le \frac{E_K+\epsilon_K}{1+\epsilon_K}.
\]
For even \(K\) with \(\epsilon_K<1\),
\[
 \frac{E_K-\epsilon_K}{1-\epsilon_K}\le p_0\le E_K .
\]
The interval can be intersected with \([0,1]\) and with certificates at other degrees. At fixed \(\rho\) the gap bound is superexponential in \(K\), and these formulas remain valid if no a priori moment or positive-to-positive ratio bound is available.

**Conditioning and an explicit test.** Coefficients of \(P_K\) alternate, hence their \(\ell^1\) sum equals \(|P_K(-1)|=\prod_\ell(1+\rho^\ell)/(1-\rho^\ell)\), bounded uniformly in \(K\) for fixed \(\rho\) by convergence of the geometric series. If each measured ratio has certified absolute error \(\eta_h\), propagate at worst \(\sum_h|[y^h]P_K|\eta_h\); \(R_0=1\) is exact. In the unrestricted case, \(\rho=1/2,K=3\) gives
\(P_3(y)=(64y^3-56y^2+14y-1)/21,\ \epsilon_3=1/21\).
Thus a rigorously positive value of \((64R_3-56R_2+14R_1-1)/21\), with \(R_h=Z(m\,2^{-h})/Z(m)\), would already provide a massless lower bound. The same logic at larger odd degrees extracts the void to high deterministic approximation accuracy from fixed positive multiples of \(m\). Those partition ratios must still be computed or bounded under the original law with certified errors uniformly in the target cutoff. No such native ratio bounds or positive lower certificate are asserted here.
