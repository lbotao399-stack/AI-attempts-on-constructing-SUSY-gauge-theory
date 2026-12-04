# Positive Chebyshev star reference for the native Ward covariance

On the even perfect plaquette cover a first-stage link owns exactly six plaquettes. Set \(t_e=\frac16\sum_{p\ni e}\operatorname{tr}(U_p)/2\in[-1,1]\), \(a=6\beta=24\log N\). The original pure Wilson weight is a field-independent constant times \(\prod_e e^{a t_e}\), with \(M=N^4\) stars. Use
\[
e^{at}=I_0(a)+2\sum_{n\ge1}I_n(a)T_n(t).
\]
The generating series \(\exp[a(z+z^{-1})/2]=\sum_{n\in\mathbb Z} I_{|n|}(a)z^n\) and positivity at \(z=6\) give \(I_n(a)\le6^{-n}e^{a(6+1/6)/2}\). Thus the relative omitted tail at degree \(k\) is at most \((12/5)N^{98}6^{-(k+1)}\). If \(k+1\ge68\log N\), then \(\log6>179/100\) makes this less than \((12/5)N^{-23.7}<N^{-23}/4\) for \(N\ge36\); the last inequality follows from \(36^{7/10}>48/5\).

Round the retained Chebyshev coefficients to exact rationals with sum of absolute errors at most \(N^{-47}/4\), using the positive Bessel series, geometric tails and rational enclosures for \(\log N\). Since \(e^{at}\ge N^{-24}\) and \(|T_n|\le1\), this costs at most another \(N^{-23}/4\) relatively. Hence \(p_k\) is an exact positive rational polynomial and \(p_ke^{-at}\in[1-\epsilon,1+\epsilon]\) for \(\epsilon=N^{-23}\). Conversion to monomials over exact rationals means positivity does not require a floating-point evaluation of the resulting coefficients.

Under \(\mu_k\propto\prod_ep_k(t_e)dH\), the unnormalized likelihood ratio \(w\) into the original pure Wilson law has range quotient at most \(B=((1+\epsilon)/(1-\epsilon))^M\). With \(h=w/\mathbf E_{\mu_k}w-1\), the bounded-ratio inequality gives
\[
\|h\|_2\le (B-1)/(2\sqrt B)
 =\sinh(M\operatorname{arctanh}\epsilon)\le2N^{-19}.
\]
Here \(\operatorname{arctanh}\epsilon\le4\epsilon/3\), \(M=N^4\), and \(\sinh u\le3u/2\) on \(0\le u\le1\). The formula is for \(\beta=4\log N\); for different spacing or rectangular volume adapt \(a,M\) explicitly.

Let \(A\) collect actual signed raw Pf-multiplied Ward or six diagonal rows and the oriented vacuum, optionally concatenating all matched masses at the same coupling. With \(b=\mathbf E_{\mu_k}A,\ C=\operatorname{Cov}_{\mu_k}(A)\), the shift in the true pure Wilson mean is in \(C^{1/2}\{u:\|u\|\le2N^{-19}\}\). This is from Cauchy's inequality on the directional covariance, including singular \(C\). It gives native linear reading, independent-history determinant, and shared-tilt matched-mass secant certificates without dividing by the configuration Pf. Native physical normalization uses the actual signed \(Z\) component rather than the reference positive gauge partition. No lower bound follows without computing reference means and projected variances at the marked scale.

Each star polynomial depends on one first-layer variable. Integrate those variables by exact Haar quaternion moments **before** any normalization or Grassmann contraction. Because each original star depends on at most one second-layer link in the period-four packing, the integrated gauge factors cluster as independent second-stage blocks of six stars. Original signed polynomial marks must still be expanded as sums of tensor monomials; no observable is assumed factorized. The second moments use the same gauge quaternions for both Grassmann replicas. Thus both Haar layers preserve a fully rational reference calculation, keeping all contacts and the native AP seam. Only the reference gauge weight has been replaced, with the certified likelihood correction above. Any nonrational coefficients of the actual observables can be enclosed separately.

Per-star degree is about \(68\log N\) as opposed to \(192\log N\) for six separate \(32\log N\) plaquette Taylor truncations. At \(N=36\), sufficient degrees are 243 versus \(6\cdot114\). This is a degree improvement, not a claim that the exterior polynomial tensor contraction is tractable or its sign has been computed.


## Exact spin contraction without forming first-link quaternion tensors

Write \(p_k(t)=\sum_{n=0}^k a_n t^n\), \(\lambda\) for the original star staple and \(z=\lambda/a\). With \(m=2j\) and \(M(z)\) the linear fundamental representation of a quaternion, the unnormalized first-link matrix moment is identically
\[
 \int p_k(z\cdot q)D^j(q)\,dH(q)
 = \operatorname{Sym}^{m}M(z)
   \sum_{\ell=0}^{\lfloor(k-m)/2\rfloor}
   a_{m+2\ell}\,
   \frac{(m+2\ell)!}{2^{m+2\ell}\ell!(\ell+m+1)!}\,\|z\|^{2\ell}.
\]
To prove the formula when \(z\ne0\), rotate \(q=(z/\|z\|)h\) and integrate the central moment. The generating series per matrix coordinate from Schur's lemma is \(2I_{m+1}(y)/y\), since \(\int e^{y h_0}\chi_{m+1}(h)dH=2(m+1)I_{m+1}(y)/y\). Its Taylor derivatives at zero give exactly the displayed factorial coefficient; regroup the homogeneous matrix factor into \(\operatorname{Sym}^m M(z)\). The identity extends to \(z=0\) polynomially. It holds also when explicit marks require half-integer spin. The normalized reference conditional moments are obtained only by dividing by this identity's \(j=0\) moment, not by the fermion sea.

After the second-link substitution \(z=B+Lq\), the scalar \(\|z\|^2\) is affine in \(q\). Thus in each spin \(m\) the high power needed per first factor is only degree \(\lfloor(k-m)/2\rfloor\) in a *single affine scalar*, plus the degree-\(m\) matrix factor. At \(k=243\) and one unmarked native replica (\(m\le4\)), total degree in the second quaternion is at most 123 per factor. Consequently six factors can be contracted as six univariate coefficient lists times the fixed band-limited matrix factors, without enumerating four-component degree-243 tensors for each original star. Different first factors in a second block generally have distinct scalar axes, so their subsequent Haar contraction is still a multivariate moment problem. Source and replicated matrix factors increase the specified spin ceilings; each is retained before contraction.

[Exact local replay](check_ward_native_chebyshev_star_reference.mjs).
