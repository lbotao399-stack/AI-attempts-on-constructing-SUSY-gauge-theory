# Exact full two-history Ward variance on the native coupled pair

## Sampling law and unbiased pooling

Use precisely the heavy \(N=36\) spectator pair and fixed physical source/exterior of WARD_NATIVE_COUPLED_PAIR_NORMALIZED_DIRECTIONAL_VARIANCE. For the original complete rows \(F\) and the true coupled Wilson probability \(W\), set \(A=\sum_j\lambda_j|F_j|\), \(a=E_W A\), \(d\nu=A\,dW/a\), \(R=F/A\) on \(A>0\), \(I=E_W F\), \(\mu=I/a\), and \(\Sigma=\operatorname{Cov}_\nu R\). The zero set has zero \(\nu\)-weight; define \(R=0\) there. The raw two-history value is \(a^2q_B\), where \(q_B=\mu^TB\mu\) and \(B=B^T\) is the physical Ward form. Pool genuinely independent reference histories via
\[
 \widehat q_B=\binom{n}{2}^{-1}\sum_{i<j} R_i^TBR_j.
\]
This is unbiased. The covariance for any symmetric \(B,C\) is exactly
\[
 \operatorname{Cov}(\widehat q_B,\widehat q_C)
 =\frac{4}{n}\mu^TB\Sigma C\mu
  +\frac{2}{n(n-1)}\operatorname{tr}(B\Sigma C\Sigma).
\]
In fact \(R_i=\mu+Y_i\), and the centered estimator is \(2\sum_i\mu^TBY_i/n+\binom n2^{-1}\sum_{i<j}Y_i^TBY_j\). Any linear term paired with a quadratic term, or different unordered quadratic pairs, gives zero after integrating an index occurring only once. For an identical pair independence gives \(\mathbb E[(Y_i^TBY_j)(Y_i^TCY_j)]=\operatorname{tr}(B\Sigma C\Sigma)\). This law gives the exact mixed covariance, so it also applies directly to the contrast \(B_P-\rho B_{\widehat\delta}\) without imposing artificial independence between numerator and determinant. With one independent pair (\(n=2\)), only half the one-history first-variation variance appears, plus the full quadratic variance. The diagonal-including plug-in \(\bar R^TB\bar R\) instead has bias \(\operatorname{tr}(B\Sigma)/n\).

## Rigorous quadratic amplitude retaining the original absolute mark

Write \(s_j=\operatorname{sgn} I_j\), \(S=\sum_j\lambda_j s_jF_j\), \(a_0=E_W S\), \(\Delta\ge a-a_0\), and \(v_S=\operatorname{Var}_W S\). For each coordinate let \(c_j=I_j/a_0\), \(H_j=F_j-c_j S\), and \(K_j=\max_i|\delta_{ij}-c_j\lambda_i s_i|/\lambda_i\). The full joint degree-eight polynomial moment gives \(h_j=E_W H_j^2\), with all shared-plaquette covariance retained. Then for \(0<d_j<a_0\),
\[
 u_j=\frac{1}{\sqrt a}\left[
 \sqrt{\frac{h_j}{d_j}+K_j^2d_j\frac{v_S}{v_S+(a_0-d_j)^2}}
 +|c_j|\sqrt{2\Delta}\right]\ \ge\ \sqrt{\Sigma_{jj}} .
\]
Indeed, use \(|H_j|\le K_jA\) and Cantelli for \(\{A<d_j\}\subseteq\{S<d_j\}\), and \((A-S)^2/A\le 2(A-S)\). Apply Minkowski to \(F_j-c_j A\) in the \(A^{-1}dW\) norm, then center at the true \(\nu\)-mean. Neither \(A\) nor its normalization is replaced by \(S\); no all-fields physical sign is assumed.

In zero-based indexing, the original forms satisfy
\[
 q_P=2(\mu_1\mu_2-\mu_0\mu_3),\qquad
 q_{\widehat\delta}=-2(\mu_4\mu_1+\mu_5\mu_0).
\]
By independence between the two histories, \(\|Y_iY'_j\|_2\le u_i u_j\). Hence the quadratic standard deviation bounds are \(D_P=2(u_1u_2+u_0u_3)\) and \(D_{\widehat\delta}=2(u_4u_1+u_5u_0)\). These are triangle bounds on the degenerate term, not a claim of diagonal \(\Sigma\). Relative standard deviations for the pooled estimator are at most
\[
 \sqrt{\frac{L_B^2}{n}+\frac{2}{n(n-1)}(D_B/|q_B|)^2},
\]
where \(L_P=.0512\), \(L_{\widehat\delta}=.0369\) are the preceding exact one-history directional certificates. This gives a bound for the original two-history signed conditional observable without any assumed positive lower bound on \(A\) or coupling of the two histories.

The standalone replay starts from the same actual orientation-resolved AP native row reconstruction, evaluates six additional contrast squares by the same joint degree-eight rule, and also performs 960 exact weighted enumeration identities for both forms and their mixed U-statistic covariance. This is a conditional variance certificate for one specified coupled fixture, not a sampler mixing bound, uniform cutoff estimate, or unrestricted Ward sign.

## Random exteriors: an exact bias and variance split

For the unrestricted mean, disintegrate the full absolute law on exterior \(E\). The correct exterior marginal is proportional to the exterior Wilson marginal times \(a(E)=E_{W(\cdot\mid E)} A\), not the Wilson exterior marginal alone. Write \(\mu_E=\mathbb E_\nu[R\mid E]\), \(\Sigma_E=\operatorname{Cov}_\nu(R\mid E)\), and \(\Gamma=\operatorname{Cov}_\nu(\mu_E)\). Pairing two conditionally independent histories **within the same exterior** changes the target:
\[
 \mathbb E[R^TBR'\mid\text{same exterior}]=q_B+\operatorname{tr}(B\Gamma).
\]
For an unbiased clustered estimator, independently sample \(n\) exteriors under the correct marginal, draw \(k\) conditionally independent inner histories in each, and use each cluster mean only in cross-exterior U-statistic pairs. Under these sampling assumptions the displayed exact pooled covariance holds with \(\Sigma\) replaced by
\[
 \Sigma_{\mathrm{cl}}=\Gamma+\mathbb E_\nu[\Sigma_E]/k.
\]
The identity is the conditional variance decomposition and makes precise which uncertainty extra inner histories cannot remove. A small fixed-exterior quadratic remainder gives no bound on the unrestricted sign, the exterior term, or the bias from reusing exteriors. Also the actual sampler needs the exterior marginal above or a separately proved correction.

An exact abstract sign-reversal control satisfies the absolute unit mark: in coordinates scaled by eight (and after common scaling of the first four physical coordinates), take equally likely conditional means \((3,1,1,3,0,0)\) and \((-3,1,1,-3,0,0)\). Each has \(P=-16/64\) while the true across-exterior contraction is \(P=2/64\). This demonstrates the statistical obstruction on bounded normalized rows; it does not claim those two points are realizable simultaneously as native Wilson exteriors.

A direct route to sharpen the bound if needed is a true fourth central moment, not further heuristic sign clipping. If \(m_j=|I_j|>0\), then for \(x\ge0\), \((x-m_j)_+\le 27x^4/(256m_j^3)\) (maximize \((u-1)_+/u^4\) at \(u=4/3\)). Consequently \(a-a_0\le(27/128)\sum_j\lambda_j\,\mathbb E_W[(F_j-I_j)^4]/|I_j|^3\). Likewise \(\nu\) still uses \(A\), but the small-denominator probability in the \(W\) step can use \(W(S<d)\le \mathbb E_W[(S-a_0)^4]/(a_0-d)^4\), capped with Cantelli. These are algebraic options requiring genuine degree-sixteen joint replay; no fourth-moment numerical certificate is assumed here.

For cost planning only, let \(a_B=4\mu^TB\Gamma B\mu\) and \(b_B=4\mu^TB\,\mathbb E\Sigma_E\,B\mu\). With budget \(C\) and costs \(c_0\) per new exterior, \(c_1\) per inner history, the first-order variance is approximately \((c_0+kc_1)(a_B+b_B/k)/C\). For strictly positive inputs its continuous minimum is \(k=\sqrt{b_Bc_0/(a_Bc_1)}\), truncated at \(k\ge1\) and checked against the exact quadratic covariance. In particular, a good local heat bath is not evidence to increase \(k\) without checking the projected exterior variance.

## Native numeric certificate

The \(1228\) AP 48-dimensional cofactor solves, three off-grid checks on all seven outputs, seven lifted first-moment overlaps, and six new degree-eight contrast squares replayed successfully. In source row order \(0,\ldots,5\) the rounded upper bounds for \(u_j/10^{-16}\) are \(2.67948,\,1.43875,\,3.22171,\,2.47397,\,1.92713,\,1.52734\). The directed normalized degenerate (quadratic) bounds are \(D_P/|q_P|<0.003977\) and \(D_{\widehat\delta}/|q_{\widehat\delta}|<0.002140\), respectively **0.3977%** and **0.2140%**. Combining in variance, not linearly, with the established first-direction cut \(d=.006\), the complete single-independent-pair relative SD is **below 3.65% for \(P\)** and **below 2.62% for \(\widehat\delta\)**. The previous raw-frame first-direction diagnostic in the native reconstruction prints a coarser, unrelated threshold grid; the \(5.12\%,3.69\%\) certified directional inputs used in the final combination are the separately exact-replayed choices from check_ward_native_coupled_pair_directional_cutoff.mjs.
