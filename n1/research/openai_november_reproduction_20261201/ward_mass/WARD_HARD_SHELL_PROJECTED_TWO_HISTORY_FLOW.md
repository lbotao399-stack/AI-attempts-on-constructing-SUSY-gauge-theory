# Critical-mass lane: project the same-history shell flow onto the original Ward reader

Keep the original physical normalized AP clock, independent histories, signs and complete sources. Suppose a differentiable matching on one set of positive folded spectral labels has been constructed on a shell path \(s\in[0,1]\). At each \(s\), let \(\nu_s\) be the probability obtained by normalizing one positive common envelope for the required folded PSD matrices, for example their trace with disjoint clock or mark tags if needed. The original signed reader kernels are retained as functions in the corresponding Radon–Nikodym densities. This is a measure among physical transfer labels (or a certified comparator on matching labels), **not** replacing the gauge Pfaffian by its modulus. Require that the same common scale multiplies all the signed one-history readings; relative scales, gap powers, tags, orientation and source effects are part of the reading kernels. Include all the same-mass numerator, denominator and benchmark kernels required by the mass corridor. Use dominated absolutely continuous path differentiation (finite labels suffice) and finite moments. Spectral matching across degeneracies or mass source derivatives have not been proved in the Wilson ensemble.

Write \(p_s,d_s\) for the native numerator and denominator divided by the square of that anchor scale. Each is an exact linear combination of products of one-history clock readings, hence a two-history expectation of a symmetric finite-rank kernel. For a fixed target \(r_*(m)=z_N(m+B_{\rm hard}/\beta)\) at a fixed chosen mass, use the signed residual
\[
 R_s=p_s-r_*d_s=\mathbb E_{\nu_s^{\otimes2}}k_s,\qquad
 h_s(x)=\mathbb E_{\nu_s}[k_s(x,Y)]-R_s.
\]
If the path ends with negative denominator, orient the initial and final residuals with the same \(\sigma=\operatorname{sgn}(d_1)\), or present the criterion separately by sign. Never assume the denominator has constant sign on the path. Let \(S_s=\partial_s\log w_s-\mathbb E_{\nu_s}\partial_s\log w_s\) be the centered score of the actual matched weight \(w_s\). Exact differentiation gives
\[
 R'_s=\mathbb E_{\nu_s^{\otimes2}}\partial_s k_s
             +2\langle h_s,S_s\rangle_{\nu_s}.
\]
The doubly centered part of \(k_s\) is orthogonal to the sum of the two one-history scores. Moreover \(h_s\) lies in the finite span of the centered **native one-history clock readings**: for \(k_s=f_s(x)^T M_s f_s(y)\) with \(M_s=M_s^T\), it is \((f_s-\bar f_s)^T M_s\bar f_s\). Thus the loss depends only on the projection of \(S_s\) on this span, and in fact only on its pairing with this single influenced direction. Any common multiplicative score cancels automatically. Unlike the absolute likelihood criterion, a large orthogonal differential score is harmless.

For exact two-arc weights with unchanged times \(t,N-t\), \(w_s(g)=A_s(e^{-tg_s}+e^{-(N-t)g_s})\), the gap part of \(\partial_s\log w_s\) is exactly \(-\ell_{\rm AP}(g_s)\partial_s g_s\), where
\[
 \ell_{\rm AP}(g)=t+(N-2t)/(1+e^{(N-2t)g}).
\]
The other term is \(\partial_s\log A_s\), plus any marked reference-weight tangent. At \(t=N/3\), a hard-band gap perturbation with large total oscillation can therefore still match the ratio if the actual thermally weighted covariance with \(h_s\) has a small *one-sided* bound. Coherent spin or clock coefficients that also change under the flow remain in \(\partial_s k_s\). The comparison must retain the derivative of all original sources and contacts before estimating it; an onsite response is not the same kernel.

Specifically, with \(\sigma R_0\ge0\), \(d_1\ne0\), and
\[
 \int_0^1[-\sigma\,\mathbb E\partial_s k_s-
                2\sigma\,\langle h_s,S_s\rangle]_+ ds
       \le \epsilon |d_1|,
\]
we get \(p_1/d_1\ge r_*-\epsilon\). The only conditioning needed for this comparison is the **final original signed denominator** at the original scale; no division occurs at intermediate times. If the shell proof gives this bound uniformly on the full mass corridor with \(\epsilon\le(3/4)z_N/\beta\), it enables the previously derived hard-shell exclusion test. The original endpoint denominator and matching at every mass tested remain separate prerequisites. Monotonicity is not needed for a uniform corridor bound; it would be an additional tool for extending sparse mass checks.

## Discrete shell update and its quadratic term

For one finite shell with \(\nu_1=\nu_0(1+u)\) and \(\mathbb E_{\nu_0}u=0\), the exact fixed-kernel change is
\[
 \mathbb E_1 k_0-\mathbb E_0 k_0
 =2\langle h_0,u\rangle_{\nu_0}
   +\mathbb E_{\nu_0^{\otimes2}} k_0(x,y)u(x)u(y).
\]
Add \(\mathbb E_1(k_1-k_0)\) exactly if the marked source changes. When \(k_0=f^TM f'\), both terms depend only on \(v=\mathbb E_{\nu_0}fu\): they equal \(2\bar f^TMv+v^TMv\). In particular, any shell with vanishing finite signed projected increment \(v\) leaves the contrast unchanged even if total variation tends to one; a large change in a hidden coordinate independent of all \(f\) verifies this. A finite update orthogonal only to \(h_0\) may still have \(v^TMv\ne0\); do not drop this two-history term when applying only finitely many large steps. Tiny directional covariance along a continuous path avoids that unsupported inference by tracking the changing \(h_s\).

8,192 exact integer fixture identities were independently checked for the paired finite-likelihood expansion and the same-history finite-rank projected tangent; no actual original interacting sign or score follows.

## Exact gauge-space realization without spectral-label matching

At fixed lattice cutoff there is another exact interpolation representation before attempting the shell comparison. As an integration anchor only, normalize the pure Wilson weight \(\nu_s\propto e^{-\sum_p\beta_{p,s}E_p}\,dU\). Take each \(f_i(U,s)\) to be the **undivided, oriented** physical Pfaffian cofactor for the full source reading, including all contact terms, or the signed vacuum slot if needed. This is not an absolute Pfaffian probability: the full signs are inside \(f\). All original ratios with one common squared physical normalization can equally be computed in this anchor, as that normalization cancels. The two-history formula above holds without diagonalizing the transfer or matching its eigenlabels. In the gauge-space representation the exact differential is
\[
 R'_s=\mathbb E_{\nu_s^{\otimes2}}\partial_s k_s
      -2\sum_p\dot\beta_{p,s}\operatorname{Cov}_{\nu_s}(h_s,E_p).
\]
The first term has exact differentiated cofactor polynomials even at Pfaffian zeros, including the original mass and source marks. Deriving a one-sided estimate of this *signed-reader* covariance and of the cofactor tangent at the actual final determinant scale remains necessary. The fixed-site onsite score bound does not supply either of these terms.
