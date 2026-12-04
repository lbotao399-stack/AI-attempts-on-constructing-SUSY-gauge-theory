# Bulk Ward sign transport by tilted sign-stratum mismatch

Keep the original \(N,m,\beta\), native AP Wilson–Majorana orientation and **full** ordered Ward tape. For \(P\) or \(\widehat\delta\), call its independent-history scalar kernel \(K(x,y)\), with the same raw source vectors and original slot order; it includes the two oriented Pfaffian cofactors and requires no division by a pointwise vacuum. Let \(\rho_0\ge0\) be the reference gauge density on the actual two histories (and any honest normalized primitive labels). In the base two-independent-history estimator it is the product of the two gauge laws. A positive original-to-reference multiplier \(L\) changes the gauge/history law only, not the spin or source tape. For example, undoing a deterministic attenuation of faces gives \(L=e^{-X}\), \(X=\sum_p t_pV_p(x)+\sum_p t'_pV_p(y)\), with the same \(V_p=1-\operatorname{ReTr}(U_p)/2\), precise local coefficients, and complete AP sources. A change of fermion mass or a replacement by a compact source is **not** covered by treating it as this multiplier. If the target requires independent histories, the total tilted law must keep that product structure, or be an honest sampling lift with that product as its physical marginal.

Write \(A_\pm=\int K_\pm\rho_0\), where \(K_+=\max(K,0)\) and \(K_-=\max(-K,0)\); define \(\mu_\pm=K_\pm\rho_0/A_\pm\) when both masses are nonzero. The actual target is negative exactly when
\[
 R\,M_->M_+,\qquad R=A_-/A_+,\quad M_\pm=\mathbf E_{\mu_\pm}L.
\]
A zero sign mass is resolved directly; zeros of the pointwise Pfaffian do not affect this decomposition. This works on the two-history absolute kernel scale, not on a pure-gauge, independently Markovized, fixed-field or signed-vacuum replacement scale. Normalizing either gauge law by its partition function only adds a common positive multiplier. In particular a large common additive shift in \(-\log L\) need not be controlled.

## Exact bound with an exceptional set weighted at the correct scale

Take **any** coupling \(\pi\) of \(\mu_-\) and \(\mu_+\); this couples sign strata only for bounding, not the histories in the estimator. Write its coordinates \((z_-,z_+)\), \(D=X(z_-)-X(z_+)\) and \(W=e^{-X(z_+)}\) for \(X=-\log L\). Then
\[
 \frac{M_-}{M_+}=\mathbf E_{\pi_W}e^{-D},
 \qquad d\pi_W=W\,d\pi/M_+.
\]
Thus \(D\le d\) outside \(B\), \(D\le D_{\max}\) on \(B\) implies
\[
 \frac{M_-}{M_+}\ge e^{-d}(1-\eta)+e^{-D_{\max}}\eta,\qquad
 \eta=\pi_W(B),\quad d\le D_{\max}.
\tag{1}
\]
Allow \(D_{\max}=+\infty\), setting its term to zero. If \(R\) times the right side exceeds one, the original target numerator is negative. To certify positive orientation, exchange the two strata. This criterion also holds when \(X\) contains an arbitrary random *shared* term in the coupling, because it cancels in \(D\); the shared term still changes \(\eta\) and must stay in \(W\). An ordinary coupling failure probability cannot be substituted for \(\eta\). One exact rational counterexample to that substitution uses source pairs with 99% good weight and 1% bad weight, where the plus likelihood is 1 on the good pair and 1000 on the bad one and the ratios are 1 and \(1/100\), respectively. The reference bad probability is \(1/100\) while the tilted bad probability is \(1000/1099\). Consequently the ratio is \(109/1099\), not \(9901/10000\).

The inequality is exact for a two-valued conditional comparison attaining its bounds. It pays for error **across the sign strata**, not a global distance of the full likelihood from one. In particular an exactly matched largest common factor does not enter the contrast cost. A deterministic one-sided gap \(D\le d\) is sufficient whenever \(d<\log R\). This includes stochastic dominance of \(X_-\) below \(X_+\) if \(R>1\), via one-dimensional quantile coupling. Quantile demands are on the genuinely normalized sign-stratum laws. Alternatively, for bounded \(a\le X\le b\), the exact single-variable audit
\[
 M_--M_+=\int_a^b e^{-x}\big(F_-(x)-F_+(x)\big)\,dx
\]
uses actual conditional CDFs of \(X\), by Stieltjes integration by parts. It can exploit regionally changing signs of the dominance rather than a global worst-case \(\sup|X|\). Binned CDFs with only interval weights can be treated by monotonicity of each CDF and exact cell extrema of \(e^{-x}\), and are valid if the sign-stratum weights are themselves genuinely enclosed.


## A raw CDF certificate without dividing by sign masses

Let \(B(x)=\int_{X\le x}(-K)\rho_0\). For \(t\ge0\), bounded \(a\le X\le b\), the exact signed target contrast has the alternative representation
\[
 -P_t=e^{-tb}B(b)+t\int_a^b e^{-tx}B(x)\,dx.
\]
This is the form to use if the sign masses or their small difference cannot be reliably normalized. Uniformly nonnegative raw cumulative \(B(x)\), together with \(B(b)>0\), is sufficient for negative sign at **every** \(t\ge0\), without a small log-likelihood range assumption. For a partition \(a=x_0<\cdots<x_n=b\), if a simultaneously validated lower interval for each left cumulative is \(L_j\le B(x_{j-1})\), and \(U_j\) upper bounds the raw positive part \(\int_{x_{j-1}<X\le x_j}K_+\rho_0\), then for \(t>0\)
\[
 -P_t\ge e^{-tb}L_{\mathrm{end}}+
  \sum_{j=1}^n (e^{-t x_{j-1}}-e^{-t x_j})(L_j-U_j).
\]
All operations are on signed/absolute original-kernel tape quantities. A common shift of all bin boundaries rescales the certificate by one positive factor. The use of \(U_j\) is necessary: just interpolating signed endpoint estimates is invalid if an unresolved positive lump can precede an offsetting negative lump within one bin. This alternative exploits the true tagged curvature distribution without forming any ratio, and still needs actual original-history samples or a deterministic outward integration for its inputs.

## Exact localized path reading and projection before measuring odds

For the one-parameter path \(L_t=e^{-tX}\), under bounded \(X\) let \(l(t)\) be the tilted log odds. Differentiation of the positive normalizers gives
\[
 l'(t)=\mathbf E_{+,t}X-\mathbf E_{-,t}X,\qquad
 l''(t)=\operatorname{Var}_{-,t}X-\operatorname{Var}_{+,t}X.
\]
This gives a native contrast in curvature means and swap errors, not a derivative of a noisy signed log. With \(X\) a local change of plaquette coefficients it uses exactly their sum of two original histories. If only a starting contrast is measured, explicit interval bounds for the variance difference along the segment yield a validated second-order remainder. The unmeasured part can fall back to \(|l''|\le(\operatorname{osc}X)^2/4\) when the same width controls both strata. Neither a compact source bound nor a vacuum-scale tagged mgf alone bounds these normalized strata on the actual signal scale.

Suppose \(L\) is measurable in an exterior \(\sigma\)-field and \(K^E=\mathbf E_{\rho_0}[K\mid E]\) is calculated with the **original** conditional measure on both histories. Substituting \(K^E\) preserves both reference and tilted signed integrals exactly. When \(K\) is the bilinear of separate history vectors and both exterior fields are conditioned separately, the projected kernel is the same ordered bilinear of independently conditioned vectors, so no same-history estimator is introduced. The absolute mass cannot increase, by conditional Jensen. For a negative numerator \(-a<0\) with absolute mass \(b\), the reference odds are \((b+a)/(b-a)\); they increase under such exact projection (to infinity if the positive stratum disappears). Likewise for any positive exterior-measurable tilt at the target. This provides a specific native sampling plan: integrate exact center-ring or other available true conditional blocks **before** calibrating the sign strata, then couple or compare the actual exterior tilt. A tilt depending on the integrated links cannot be moved through this operation: retain it in the original conditional and compare using the exact conditional tilted kernel instead. This is not a claim that any available exact conditional projection already reaches a usable odds gap.

This gives a sufficient test for transporting the sign under a same-source localized gauge-law perturbation. No actual bulk sign-stratum numerical data, starting heavy \(P<0\), mass deformation, or score changes are asserted. Synthetic rational tests exercise the exact weighted coupling ratio, bad-weight failure, positive exterior projection, and independent-history factorization.
