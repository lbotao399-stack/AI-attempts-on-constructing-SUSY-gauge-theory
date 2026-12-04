# Grading-free native odd AP band certificate from two positive marks

Use the same original Gauss-projected positive transfer \(T\) and fixed bare parameters at one spatial cutoff as AP_NATIVE_PARITY_TRACE_OVERLAP_GATE.md. Let \(O=O^\dagger\) be the actual odd physical mark, including any contact convention. For a positive integer \(k\), write
\[
 Z_k=\operatorname{Tr}T^k,\quad \rho=T^k/Z_k,\quad
 B=\operatorname{Tr}(\rho O\rho O),\quad U=\operatorname{Tr}(\rho O^2).
\]
These are **ungraded AP traces**; they need no periodic or parity-marked estimate. For an operator realized by a fixed two-step strip use exactly that operator in \(B,U\), counting its transfer steps in the circumference (not in the free arc powers). \(U\) needs the true contact-completed operator product or its reflected norm. No literal coincident Grassmann multiplication, rescaled unrelated current, or fixed-field integrand is interchangeable with it.

Pair the parity-opposite energy eigenstates \(i,j\), counting each undirected pair once; same-parity entries of \(O\) vanish. Put \(x_i=\lambda_i^k/Z_k\). Each pair contributes
\[
 U_{ij}=(x_i+x_j)|O_{ij}|^2,\qquad
 B_{ij}=2x_ix_j|O_{ij}|^2=h_{ij}U_{ij},\qquad
 h_{ij}=\frac{2x_ix_j}{x_i+x_j}.
\]
Zero-norm pairs are irrelevant. Positive complete transfer traces, not integrand positivity, justify the decomposition. Since \(x_i+x_j\le1\), all \(h_{ij}\le1/2\). On pairs with absolute lattice gap \(|\log(\lambda_i/\lambda_j)|>\ell/N\), one has \(x_i/x_j\) or its reciprocal \(>c=\exp(k\ell/N)\), so
\[
 h_{ij}\le h_*=\frac{2c}{(1+c)^2}=\tfrac12\operatorname{sech}^2(k\ell/(2N)).
\]
This threshold is sharp even with only two levels (take the prescribed ratio with total weight approaching one). Thus \(r=B/U>h_*\) forces actual odd source weight in the band. If \(U=0\), both trace marks are zero on the support and the test gives no signal.

## Explicit original-clock lower bound, including both AP arcs

Take \(k=t=N/3\) for genuine slice marks and admissible \(N\). The original normalized separated correlator projected to \(|\log(\lambda_i/\lambda_j)|\le\ell/N\) is
\[
 C_{\rm band}(t)=Q^{-1}\sum_{\rm band}\frac{x_i+x_j}{2}\,h_{ij}U_{ij},\qquad
 Q=Z_N/Z_k^3,\quad 0<Q\le1 .
\]
In particular
\[
 C_{\rm band}(t)\ge (U/Q)\,\Phi_{h_*}(B/U)
\]
where \(\Phi_h(r)=0\) for \(r\le h\); for \(0<h\le1/4\), it is \(4h(r-h)\) on \(h<r<2h\) and \(r^2\) above; for \(1/4<h<1/2\), it is \((r-h)/[4(1/2-h)]\) above \(h\). This follows from \((x_i+x_j)/2\ge h_{ij}\) and the convex lower envelope of zero on \([0,h_*]\), \(h_{ij}^2\) above \(h_*\), applied with probability mass \(U_{ij}/U\). The linear segment joins \((h_*,0)\) to the tangency at \(2h_*\), or to the endpoint \(1/2\) if the tangency is unavailable. It is conservative for the *closed* band (boundaries may be assigned to the tail in deriving the lower bound). At \(\ell=3\log3\) it yields \(C_{\rm band}(N/3)\ge 2(B-3U/8)_+/Q\).

More generally if the original two arc powers are \(a,b\ge k\), let \(d=(a+b)/k-1\ge1\), and \(Q=Z_{\rm AP}(N)/Z_k^{(a+b)/k}\) with the actual circumference, including the true source strip counts. The raw pair multiplier relative to \(h_{ij}U_{ij}\) is
\[
 \frac{x_i^{a/k-1}x_j^{b/k-1}+x_i^{b/k-1}x_j^{a/k-1}}2
 \ \ge (x_ix_j)^{(a+b)/(2k)-1}\ge h_{ij}^{d-1}.
\]
Thus the analogous bound uses the convex lower envelope of \(h_{ij}^d\) above threshold (zero below). For \(d>1\) its joining point is \(\min(1/2,dh_* /(d-1))\); for \(d=1\) it joins at \(1/2\). Use the actual \(Q\) if the circumference includes strips. This construction keeps both directions, never assuming one AP image negligible or moving the grading through an odd source.

## Ungraded top-pair variant and a fallback with just one grade estimate

Let \(\theta_\pm=\lambda_\pm^k/Z_k\) denote the largest weights in each parity. When these maxima exist, \(r\le 2\theta_+\theta_-/(\theta_++\theta_-)\) by monotonicity of the harmonic mean. Therefore \(\theta_++\theta_-\ge2r\) and
\[
 b=\tfrac12(1-\sqrt{1-2r})\ \le \theta_s\le 1-b
\]
because the other weight is \(\le1-\theta_s\). The bound \(E=1-2r\) controls total mass except for one top state in each parity. If \(r>3/8\), then \(b>E\), so each top is simple. Every non-top pair has one member of weight at most \(E\), hence \(h_{ij}\le2E(1-E)<r\). Subtracting this contribution gives \(|O_{+-}|^2\ge 2U(r-2E(1-E))>0\), using \(2\theta_+\theta_-\le1/2\). This also gives \(|\log(\lambda_+/\lambda_-)|\le k^{-1}\log((1-b)/b)\). Normalize the physical thermal top weight by \(\lambda_s^N/Z_N=\theta_s^{N/k}/(Z_N/Z_k^{N/k})\) on the same original spatial lattice.

If \(r\) has not been read or the contact norm is inconvenient, combine *one absolute balance estimate* \(|\operatorname{Tr}(\Pi T^k)|\le\varepsilon Z_k\) with ungraded purity \(M=\operatorname{Tr}T^{2k}/Z_k^2\), without computing the grade of \(T^{2k}\) or any relative accuracy for the small graded trace. Set \(a_{\rm lo,hi}=(1\mp\varepsilon)/2\). The true normalized parity purity is at least \(f(a)=(M-(1-a)^2)/a^2\) if \(a\in[a_{\rm lo},a_{\rm hi}]\) is its mass. The derivative \(f'(a)=2(1-M-a)/a^3\) changes from positive to negative, so a common exact lower bound is the minimum at the two endpoints (use a lower endpoint for \(M\)). If this is \(R_*>1/2\), both top states are simple and have a fraction at least \((1+\sqrt{2R_*-1})/2\) of their sector. In particular the ratio \(\lambda_+^k/\lambda_-^k\) is between \(a_{\rm lo}p_*/a_{\rm hi}\) and its reciprocal. This uses the physical grade only as a bounded absolute side-input; there is no need to determine the sign, or divide by its nearly cancelling value. The odd-source overlap still needs an actual mark unless certified separately.

The included exact integer replay checks 37,236 comparisons including 742 positive certificate fixtures. These are sufficient finite-cutoff conditions, not measurements. All traces must be taken at the original Ward-admissible mass on the same history. No \(\mathcal N=1\) continuum or score consequence follows without actual \(B,U\) and trajectory data.
