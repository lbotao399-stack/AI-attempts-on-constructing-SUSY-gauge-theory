# Normalized Ward first-variation variance on the complete coupled spectator pair

Use the actual fixed \(N=36\) heavy exterior and true two-link Wilson probability \(W\) of WARD_NATIVE_COUPLED_PAIR_ABSOLUTE_SECOND_MOMENT. The only two varied links are the shared-plaquette spectator pair; original signed seven-row vector \(F\), source clock, orientations and both source clovers are unchanged. Define \(A=\sum_j\lambda_j|F_j|\), \(a=\mathbb E_W A\), actual normalized sampling law \(A\,dW/a\), and readout \(R=F/A\). Write \(I=\mathbb E_W F\), \(\mu=I/a\). Use the convention \(R=0\) on the null event \(A=0\). No lower bound on \(A\) there is assumed.

Let \(S=\sum_j\lambda_j s_jF_j\) with \(s_j=\operatorname{sgn}(I_j)\), \(a_0=\mathbb E_W S\), and \(\sigma_S^2=\operatorname{Var}_W S\). Globally \(-A\le S\le A\). The previous directed square-moment bounds give \(0\le a-a_0\le\Delta\), even when some individual rows flip. For a deterministic read direction \(z\), set \(c=z^TI/a_0\), \(H=z^TF-c S\), and \(K=\max_j |z_j-c\lambda_j s_j|/\lambda_j\), so \(|H|\le KA\), \(\mathbb E_W H=0\). At any \(0<d<a_0\) one has
\[
 \int\frac{H^2}{A}\,dW
 \le\frac{\mathbb E_WH^2}{d}
   +K^2d\,\frac{\sigma_S^2}{\sigma_S^2+(a_0-d)^2}.
\]
The first term uses \(A\ge d\); on the complement \(H^2/A\le K^2A\le K^2d\), and Cantelli uses \(\{A<d\}\subseteq\{S<d\}\). Likewise \(\int(A-S)^2/A\,dW\le2\Delta\). Minkowski in the original \(A^{-1}dW\) norm, followed by centering at the actual mean, gives the fully normalized bound
\[
 \operatorname{sd}_{A\,dW/a}(z^TR)\le
 \frac{\sqrt{\mathbb E_WH^2/d+
 K^2d\,\sigma_S^2/[\sigma_S^2+(a_0-d)^2]}
       +|c|\sqrt{2\Delta}}{\sqrt a}.
\]
The signed polynomial \(S\) is only a mathematically convenient comparator; the original \(A\) is still the sampling denominator. Computing \(\operatorname{Var}_W S\) and \(\mathbb E_WH^2\) uses **joint** physical quadratic moments, not separate marginal norm maxima.

For either oriented bilinear Ward form \(B\), choose \(z=2BI\), using the true Wilson-only mean. In the actual absolute reference the one-history first variation of \(\mu^TB\mu\) is \(z/a\), and the absolute-reference signed value is \((I^TBI)/a^2\); hence the relative bound is \(a\,\operatorname{sd}(z^TR)/|I^TBI|\). This is the linear variance contribution in the usual two-independent-history decomposition. It is **not** a bound on the bilinear variance term \(\operatorname{tr}(B\Sigma B\Sigma)\), nor on orbit-to-orbit/exterior uncertainty.

## Native numerical bound

The directed coupled-pair replay gives \(a_0\approx1.49969625106\), \(\sigma_S^2<0.000197287\), and \(\Delta<0.00006800743\). It yields \(\sqrt{\mathbb E H_P^2}<1.75584\times10^{-31}\) and \(\sqrt{\mathbb E H_{\widehat\delta}^2}<1.13229\times10^{-31}\). These are centered against the shared amplitude of the same native source rows. The corresponding \(K\) bounds are \(3.36435\times10^{-27}\) and \(2.06627\times10^{-27}\). Using the common cutoff \(d=0.006\) in the displayed analytic bound gives conservative one-history relative first-variation standard deviations **below 5.12% for \(P\)** and **below 3.69% for \(\widehat\delta\)**, with the actual sign and normalization. This retains the separate rare small-denominator term and the true absolute-versus-signed mark loss. The elementary final cutoff comparison can also be replayed with the rounded outward inputs above; it is not a direct claim that the true standard deviations equal these upper bounds.

The coupled moment and cofactor proof is unchanged; the first-variation calculation treats two extra signed square polynomials and the signed mark square by the same exact degree-eight rule. The small retained exterior does not model the unrestricted lattice, and the complete two-history variance or endpoint sign remains open.
