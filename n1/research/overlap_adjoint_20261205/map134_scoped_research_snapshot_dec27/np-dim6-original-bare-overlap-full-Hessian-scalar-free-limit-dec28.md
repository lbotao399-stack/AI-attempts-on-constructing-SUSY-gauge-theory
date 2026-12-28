# Original complete bare Hessian scalar: free limit via undivided local parametrix

Signed /root/np_coefficient_rg, Dec28. This upgrades the actual strict bare projector-metric lemma to the complete uncentered bare overlap Hessian contact. Uses literal original Common retained absolute estimate blob12bdbf486f0432f8c14c37b4f4e2107536bf0b27 Eq(1) at fixed physical d,t, actual microscopic flag of Startup71c4234… §1; Words72170af7… Eqs(2),(3) original uncentered \(\lambda\), centered contact and absolute word transport; Measure1fd51842… §§3–5 actual Pf0 and free Wilson symbol; original admitted H gap. No division by D on singular configurations, no new auxiliary fit. Cutoff first at fixed selected d, then original volumes. Conclusion concerns ordinary bare scalar, NOT the physically subtracted neutral dimension-six mean.

## 1. Exact undivided bare covariance and actual absolute row estimate

Let \(p_0(U)=\int e^{\mathcal B}d\lambda\), \(\mathcal B=\lambda^T C D_U\lambda/2\), with the original positive-exponent normalization. Define the matrix at every admitted U
\[
 K_U=-\left(\int \lambda\lambda^T e^{\mathcal B}d\lambda\right)C .
\]
This is a finite Pfaffian minor polynomial, equal to \(p_0D_U^{-1}\) when invertible. The exact finite cofactor identity
\[
 D_UK_U=K_UD_U=p_0\,1
\]
holds also on singular strata (ordinary Grassmann integration by parts, no inverse). Under a site gauge transformation it conjugates in the full spin-color space. The raw \(\lambda\lambda\) pair differs from the centered original X-pair by the single literal on-site \(C^{-1}\) contact times \(p_0\), with the complete field-order phase of Words. Thus the actual Common retained estimate for two centered sites and zero or one microscopic flag gives, with \(Y=x_N,\ \epsilon=10^{-9}\),
\[
 \frac1{\mathcal Z}\int {\bf1}_{\mathcal B}\|K_U(v,w)\|\,d\mu
 \le C_{t,d}Y^{2\epsilon}e^{-qS_N^{3/2}}
       \min\{M_{t,N},1+d(v,w)\}^{-3+2\epsilon}
 \tag{1}
\]
for q=0 or1 and the indicated actual flag event. The on-site contact by itself follows from the same empty-word flag bound. The conversion uses the finite physical complete-line evaluation at t, followed by the conditional probability identity of the original auxiliary histories, hence also controls the absolute value before the original gauge average. Uniform in specified sites and arbitrary bounded row coefficients, including deterministic gauge frames chosen measurably from the local U. The fixed d,t constant is allowed to depend on that period. This bound estimates the undivided pair, not the conditional inverse, and the original positive p0 normalization is unchanged.

## 2. Free AP inverse bound, uniformly in the fine period

At the trivial gauge field the original overlap matrix has free symbol
\[
 D_0^{-1}(p)=1-i\gamma\cdot\sin p/(W(p)+b(p)),
 \quad b=-1+\sum_\mu(1-\cos p_\mu),\quad W^2=b^2+\sum_\mu\sin^2p_\mu .
\]
The only singularity is p=0; no such mode is on the actual all-axis AP grid. Near zero the nonconstant term and its fixed j-th momentum derivatives are bounded by \(C_j |p|^{-1-j}\); elsewhere analytic. A dyadic smooth partition of the periodic BZ into shells of radius \(\lambda\ge c/n_N\) gives the uniform counting-space kernel estimate
\[
 |D_0^{-1}(v,w)|\le C(1+d(v,w))^{-3}.
 \tag{2}
\]
Proof: a shell contains at most \(C(n_N\lambda)^4\) points and its normalized absolute sum is ≤\(C\lambda^3\). A k-fold mesh difference in the largest distance coordinate has size ≤\(C(n_N\lambda)^{-k}\lambda^{-1}\). Discrete summation by parts on the periodic momentum grid (its half-mesh shift changes only a phase, no boundary term) divides by \(|e^{2\pi i(v-w)_\mu/n_N}-1|^k\), bounded below by a constant times \((d(v,w)/n_N)^k\). Thus each shell is bounded by \(C_k\lambda^3\min(1,(\lambda d)^{-k})\). The last shell at scale \(n_N^{-1}\) is bounded directly by \(Cn_N^{-3}\). Sum with k>3. Constant identity kernel is local. Fixed-offset entries converge to the infinite-cover kernel by ordinary Riemann convergence of the truncated smooth shell sum and the uniform small-momentum bound. No mass regulator is inserted.

## 3. Local bare inverse comparison on actual weak patch

Choose \(R=\lfloor Y^{1/100}\rfloor\) in microscopic units. Take one fixed enlarged box, say side \(8R\), about the marked link or root, contained in the fundamental box for sufficiently fine cutoff. Let B be its good event, no actual microscopic flag in it. By (1) with empty word and a union over O(R^4) sites, together with the original positive p0 law, its failure probability is at most \(C_{t,d}R^4e^{-S_N^{3/2}}\). The same union with the two-letter bound (1) pays the absolute original K pair on the failed event.

On B use an axial rooted tree gauge inside this simply connected box, extended arbitrarily outside. As in the companion metric proof every link in the box is within \(\eta=C R^2\tau_N,\ \tau_N=Y^{-1/2}S_N\), of identity by a coordinate filling of the tree loop. The gauge-transformed D and K still satisfy the exact cofactor identity. Write them \(D'_U,K'_U\) in that gauge; (1) holds for their absolute spin/color rows. The admitted H gap implies the needed local **pointwise envelope**
\[
 |(D'_U-D_0)(v,w)|\le C(\eta+e^{-cR})e^{-c'd(v,w)}
 \tag{3}
\]
for v in the inner box of radius R and w arbitrary. Indeed \(\epsilon_U-\epsilon_0=-\pi^{-1}\int R_U(H_U-H_0)R_0\,d\omega\); split the sparse H difference into its inner weak part and remote part. The two uniformly exponential resolvents give the convolution envelope and a spare exponential of distance to the remote part. Norm factors \((\gamma^2+\omega^2)^{-1}\) integrate. In particular the sum over w of the supremum over B of (3) is \(C(\eta+e^{-cR})\). This is stronger than a pointwise-in-U total row bound, which would not suffice when paired with the absolute integrated K estimate.

For x,y within distance R/16 of the chosen marked link, use a smooth discrete cutoff \(\chi_R\) centered at x, equal one in its R/4 ball and supported in its R/2 ball. The same gauge chart applies at every such x,y. Set \(Q_R(x,z)=D_0^{-1}(x,z)\chi_R(z)\). Then
\[
 Q_R D'_U=\delta_x+E_{\rm bd}+E_{\rm field},\qquad
 E_{\rm bd}=D_0^{-1}[\chi_R,D_0](x,\cdot),\quad
 E_{\rm field}=Q_R(D'_U-D_0).
\]
The free overlap D0 is exponentially local. On the annulus \(R/8\le d(x,w)\le R\), the kernel in (2), the factor \(|\chi_R(z)-\chi_R(w)|\le C d(z,w)/R\), and the exponential D0 sum bound \(|E_{\rm bd}(w)|\le CR^{-4}\). Contributions from z-w beyond a fixed fraction of R decay exponentially. On the complement of that annulus any nonzero cutoff difference forces such a long bond; one endpoint lies in the O(R^4) cutoff neighborhood, so the total off-annulus absolute norm is ≤\(C R^C e^{-cR}\), not a volume factor. Thus the annulus norm is bounded independently of R. By (2), \(\sum_{z\le R}|D_0^{-1}(x,z)|\le CR\). From (3),
\[
 \sum_w\sup_B |E_{\rm field}(w)|
 \le C R(\eta+e^{-cR})\le C R^3\tau_N+C R e^{-cR}.
\]

Multiply the exact cofactor equation on its left by \(Q_R\); for y in the inner neighborhood its right side is \(p_0D_0^{-1}(x,y)\). Taking the original normalized absolute integral on B and applying (1), the two errors are bounded by
\[
 C_{t,d}Y^{2\epsilon}
 \left(R^{-3+2\epsilon}+R^3\tau_N+R^C e^{-cR}\right).
\]
The boundary annulus is at distance comparable to R from y; the cap \(M_{t,N}\) is much larger than R, and for the field error use the crude near bound in (1). The bad event contribution is bounded by \(C R^4Y^{2\epsilon}e^{-S_N^{3/2}}\), via the one-flag union and the positive p0 bound. Define gauge chart arbitrarily there. We obtain the exact actual integrated comparison
\[
 \boxed{\ \sup_{x,y\ {\rm inner}}
 \frac1{\mathcal Z}\int
 \|K'_U(x,y)-p_0(U)D_0^{-1}(x,y)\|\,d\mu
 \le C_{t,d}Y^{2\epsilon}
  \left(R^{-3+2\epsilon}+R^3\tau_N+R^Ce^{-cR}+R^4e^{-S_N^{3/2}}\right)=o(1).\ }
 \tag{4}
\]
The scale choice makes \(Y^{2\epsilon}R^3\tau_N=Y^{-0.47+2\epsilon}S_N\to0\). All fields and the single physical denominator are original. This avoids interpreting an arbitrary conditional inverse at a chiral rank loss; only the cofactor and its original absolute bound are used. It is an integrated local gauge-frame statement, not a gauge-variant physical field or an all-scale norm assertion.

## 4. Actual complete scalar Hessian contact, not just the metric

The complete actual bare scalar link-Hessian is
\[
 h_\ell(U)\,p_0(U)=\frac12\sum_a\operatorname{Tr}(K_U\,d_{\ell,a}^2D_U).
 \tag{5}
\]
It is the undivided Berezin coefficient of \(\sum_a d_{\ell,a}^2\mathcal B\) with the sign from the positive exponent. In particular it includes all contact terms of the original uncentered integration variable. At singular U interpret (5) by the cofactor formula, not by the displayed scalar quotient. The sum over color is gauge invariant, since the link generators rotate by an orthogonal matrix in the same local gauge frame as above.

From the exact resolvent second derivative formula of the companion Hessian note and finite-rank supports of \(H_i,H_{ii}\),
\[
 |d_i^2D_U(v,w)|\le C e^{-c(d(v,\ell)+d(w,\ell))}
\]
uniformly in the original admitted gap. In the weak patch compare with trivial free U by splitting every resolvent difference and every local H_i,H_ii difference; the same proof as (3), with a smaller exponential reserve to pay the distance to the remote difference, gives on B the **pointwise uniform** envelope
\[
 |d_i^2D'_U(v,w)-d_i^2D_0(v,w)|
 \le C(\eta+e^{-cR})e^{-c'(d(v,\ell)+d(w,\ell))}.
 \tag{6}
\]
No overlap D inverse is used for (6). The resolvent frequency factors for first/second derivative are absolutely integrable. Thus all coefficient suprema are absolutely summable with constants independent of V.

Use (4) for the trace with free \(D_0''\) on the inner neighborhood; outer endpoint tails cost only \(C Y^{2\epsilon}e^{-cR}\) by (1). The difference of the actual and free source kernels costs \(C_{t,d}Y^{2\epsilon}(\eta+e^{-cR})\) by (6) on B; on its complement use the one-flag union, the uniform exponential source majorant and (1). Consequently
\[
 \lim_{N\to\infty}\frac1{\mathcal Z}\int p_0(U)h_\ell(U)d\mu
 =h_*:=\frac12\sum_a\operatorname{Tr}_{\mathbb Z^4}
        \big(D_0^{-1}d_{\ell,a}^2D_0\big).
 \tag{7}
\]
The free infinite-cover trace is absolutely convergent by (2) and the local source envelope. The finite free AP expression converges to it by the fixed-offset convergence in §2 and the exponential endpoint sums. The limit is independent of fixed physical d, so also survives the originally prescribed subsequent volume limit. No numerical sign of \(h_*\) is declared here.

Combining (7) with the strict actual metric limit \(m_*>0\) of the companion lemma gives the original complete acceleration contribution's actual ordinary bare limit \(h_*+m_*/4\) (after the same undivided evaluation on rank-loss points). Thus it is no longer justified to discuss only the definite metric and an entirely unbounded conditional inverse: both **complete** ordinary bare scalar limits have explicit original free trace formulas. However this calculation is an unscaled microscopic one-point, not the physical dimension-six scalar coefficient after the original affine scalar subtraction, actual Ward compensation, and exact fixed high reference inverse. In particular a finite free trace limit does not determine the \(a_N^6\)-order neutral term in that uncentered ledger, nor any nonzero beyond-all-orders vacuum correction. No score claim.
