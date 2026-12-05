# B08.5: two-sided original-pivot taper and a same-body rank-four test of the soft gap tail

December 5, 2026. Work on actual admitted AP adjoint-overlap histories at original \(b\asymp N\), with literal \(Q Q^\dagger=I\), \(P=Q^\dagger Q\), \(F=I-P\), \(A=D+\alpha P\), and \(\alpha,\eta\asymp b^{-1}\). The original positive body density is always \(p_A\); stabilizers are diagnostic only. This tapers the original pivot, not the bare \(D\): exact bare \(D\) zeros already stably captured by \(P\) need not be counted as problematic. All statements about a regular original inverse use the original regular body support.

## Two original singular sides and one genuinely stable diagnostic

For \(0<\kappa\le1\), \(s=\kappa/b\), set
\[
 L_R=s^2(A^\dagger A+s^2 I)^{-1},\quad
 L_L=s^2(AA^\dagger+s^2 I)^{-1},\quad
 B=F(L_R^2+L_L^2)F/2,\quad T=(A+\eta B)^{-1}.
\]
They are the actual pivot-side filters, including the native rooted contact before taking singular values. Since \(\Gamma A\Gamma=A^\dagger\), \(\Gamma\) exchanges \(L_R,L_L\) and \(B\) respects the original charge and chirality structure. The native antiunitary \(\mathcal J\) commutes with these objects, \(QB=0\), and \(0\le B\le I\). Do not assume \(F\) commutes with either filter.

The exact scalar inequality \(x^2/(x^2+s^2)\le x/(2s)\) gives
\(\|u\|\le (2s)^{-1}\|Au\|+\|Pu\|+\|L_R Fu\|\). If \(f=(A+\eta B)u\), accretivity gives
\[
 \alpha\|P u\|^2+\tfrac{\eta}{2}
 (\|L_RFu\|^2+\|L_LFu\|^2)\le\|f\|\|u\|.
\]
Also \(\|Au\|\le\|f\|+\eta\|B^{1/2}u\|\). Substituting and absorbing the square root gives \(\|T\|\le C b\kappa^{-2}\) on every original admitted field, including original pivot zeros. This requires no site-fraction or near-flat reference.

The weighted norm follows by applying the actual Hermitian dilation to \(A\), not its normal approximation. Under \(e^{a\ell}\) for unit Lipschitz \(\ell\), its norm perturbation is \(O(a)\) when \(a b\lesssim1\): the true \(D\) is exponentially local and the cell contact coefficient \(\alpha\) multiplies \(O(ab)\) for \(P\). Then the two dilation resolvents at \(\pm is\) give \(\|L_{\#,a}-L_\#\|\le C a/s\) for \(a\lesssim s\). The weighted perturbation of \(A+\eta B\) is \(O(a/\kappa)\), so at \(a=c\kappa^3/b\), \(c\) fixed small, the weighted norm of \(T\) is \(O(b\kappa^{-2})\). For fixed \(\kappa>0\) this is a genuine \(b\)-scale estimate. A cutoff-dependent vanishing \(\kappa\) does not retain fixed physical locality; any double limit must independently justify that issue.

## Exact true positive cofactor with a subphysical original-pivot spectroscopic cut

For an actual condensed coarse row \(\nu\) at fixed original coarse field let \(x=TQ^\dagger\nu\), \(S=A^{-1}\), and define \(J_R=\mathbf1_{[0,h/b)}((A^\dagger A)^{1/2})\), \(J_L=\mathbf1_{[0,h/b)}((AA^\dagger)^{1/2})\), with \(H_\#=I-J_\#\). The physical compressed diagnostic reentry is exactly
\[
 d_\nu=\alpha Q(S-T)Q^\dagger \nu=\alpha\eta Q S Bx .
\]
Stabilized energy sharpens to \(\eta\|L_\#F x\|\le C\|\nu\|\), by optimizing \(\|Qx\|\|\nu\|-\alpha\|Qx\|^2\). Split each branch \(F L_\#^2 F x\) between its two filters. For the hard sandwich put \(u_\#=H_\# L_\#^2 F x\). The central observation directly uses the original same-history positive response, so the two singular sides cause no mistaken \(S\) estimate:
\[
 \operatorname{Re}\langle F u_\#,S F u_\#\rangle
 \le 2\operatorname{Re}\langle u_\#,S u_\#\rangle+
      2\operatorname{Re}\langle P u_\#,S P u_\#\rangle
 \le 2(b/h+1/\alpha)\|u_\#\|^2 .
\]
The first inequality is the triangle square for the positive form \(\operatorname{Re} S\). For an \(AA^\dagger\)-hard row use \(S\) on its own left singular subspace, \(\|S H_L\|\le b/h\); for an \(A^\dagger A\)-hard row first use \(\operatorname{Re}S=\operatorname{Re}S^\dagger\) and then \(\|S^\dagger H_R\|\le b/h\). The second term uses \(\|\alpha P S P\|\le1\) by the original contact. Therefore this argument does not assume that \(S\) itself is normal, nor use \(S H_R\).

For each branch, by original accretivity \(\|\alpha\eta QS F u_\#\|^2\le\alpha\eta^2\operatorname{Re}\langle Fu_\#,SFu_\#\rangle\). The allowed hard residual is consequently
\[
 \|\text{hard right reentry}\|\le
 C\sqrt{1+1/h}\,\frac{\kappa^2}{\kappa^2+h^2}\,\|\nu\|.
\]
E.g. \(h=\kappa^{3/4}\) gives \(O(\kappa^{1/8})\) and leaves only singular values strictly below the physical \(1/b\) scale on the original pivot. The remaining exact right vector is
\[
 r=\tfrac12 F( L_R^2 J_R+L_L^2 J_L )F x.
\]
It lies in \(F(\operatorname{ran}J_R+\operatorname{ran}J_L)\), not necessarily either spectral subspace after the final \(F\). Use its positive charge/chiral orbit detector, normalized by \(C b^2\|\nu\|^2\) in the outer product, and define the original conditional first raw-cofactor ratio \(h_{\kappa,h}^{\mathrm{raw}}=\mathbb E_A\operatorname{Re}\langle r,Sr\rangle/(2C b^2\|\nu\|^2)\) exactly as for the earlier \(D\)-taper. The auxiliary detector parameter keeps \(r\) fixed; \(p_A\) is still the original body. At original zero-body fields set the detector zero for this weighted normalization; this is not a claim about other raw insertions there. Thus
\[
 \frac{(\mathbb E_A\|d_\nu\|^2)^{1/2}}{\|\nu\|}
 \le C\sqrt{1+1/h}\frac{\kappa^2}{\kappa^2+h^2}
       +C\sqrt{h_{\kappa,h}^{\mathrm{raw}}/b}.
\]
In the massless law \(\alpha\eta^2\operatorname{Re}\langle r,Sr\rangle
=\|\alpha\eta QS r\|^2+\alpha\eta^2\|r-\alpha P S r\|^2\), with second term \(O(\alpha)\|\nu\|^2\) at \(h=\kappa^{3/4}\) because both original compressed actions contract and the hard estimate is bounded. Accordingly this source-specific positive first coefficient really controls the right residual up to the stated errors. At a **fixed original positive** \(m\), the same sufficient inequalities hold with actual \(D_m\) and actual \(p_{A_m}\) (original positive-mass law, not the massless law). The last equality then has coefficient \(1/(1+m)\) on the second term and an additional positive \(\alpha\eta^2m\,\|S r\|^2/(1+m)\), from \(\operatorname{Re}D_m=(D_m^\dagger D_m+mI)/(1+m)\); no equivalence with a small reentry is claimed at positive \(m\). This packet does not establish the residual bound on either moving or fixed law.

## Legal adaptive proxy and a rank-four tail witness

Write \(g=b\sigma_{\min}(A)\) on regular original body histories. If \(\kappa\le g\), \(\|B\|\le(\kappa/g)^4\). When \(C\kappa^4/g^5\) is small, \(\eta\|S\|\|B\|\le1/2\), so \(\|T\|\le2\|S\|\). Original and stabilized real part identities give \(\|Q S\|^2\le\|S\|/\alpha\) and \(\|TQ^\dagger\|^2\le\|T\|/\alpha\), using both \(S^\dagger(\operatorname{Re}A)S=\operatorname{Re}S=S(\operatorname{Re}A)S^\dagger\). Thus the same-history operator error is \(O(\kappa^4/g^5)\) on that event. Globally \(\|\alpha Q(S-T)Q^\dagger\|\le2\) by contact contraction. In particular, at fixed \(\kappa\le1\), the actual normalized unconditional or original-fiber mean-square error is at most
\[
 C\,\mathbb E_A\min\{1,\kappa^8/g^{10}\}.
\]
The small \(g\) tail here concerns the original full pivot, not bare \(D\) zeros. An adaptive \(\kappa(U)\) chosen before an auxiliary detector derivative, taking \(\lesssim\varepsilon^{1/4}\min(1,g)^{5/4}\), has pointwise error \(O(\varepsilon)\) on regular original fields. But a volume-independent physical-range comparison must use a deterministic positive floor \(\kappa_-\); the exceptional set is precisely \(g\lesssim\kappa_-^{4/5}\varepsilon^{-1/5}\). No positive floor works by this argument unless the original probability of that exceptional set is controlled.

There is an exact native, source-free, single rank-four **upper witness for that probability**. On an original regular pivot choose \(u\) a normalized minimum-\(|\lambda|\) eigenvector of the Hermitian \(\Gamma A\), so \(A u=\lambda\Gamma u\), \(|\lambda|=\sigma_{\min}(A)\). Let \(E(u)\) be the actual orthogonal projection onto the charge-chiral orbit of \(u\), rank at most four. It includes \(\Gamma u\), and \(E(u) S E(u)\Gamma u=\lambda^{-1}u\), hence \(\|E(u) S E(u)\|=|\lambda|^{-1}\). Its compressed inverse is accretive and charge compatible; each singular occurs in a pair because its squared singular operator commutes with the quaternionic reality. The original positive Pfaffian comparison with this adaptive detector gives
\[
 \frac{p(A+\eta E(u))}{p_A}
 =|\det(I+\eta E(u) S E(u))|^{1/2}
 \ge \sqrt{1+(\eta/\lambda)^2}.
\]
This follows by taking determinants in \((I+\eta M)^\dagger(I+\eta M)\succeq I+\eta^2M^\dagger M\) and retaining the two largest singular factors. To make the selector gauge covariant even at eigenvalue ties, choose the sign by an invariant ordering and average this Pfaffian over uniform unit vectors in the exact chosen eigenspace. Each insertion is still rank at most four and the inequality is pointwise; no sum over all fine eigenvalues or arbitrary gauge choice enters. Set it to zero on original zero-body fields for this ratio test. Hence for all \(t>0\) the genuine original conditional (or unconditional) probability satisfies
\[
 \Pr_A(g<t)\le C\,t\,\frac{Z_{\rm spectral\ rank\,4}}{Z_A},\qquad
 Z_{\rm spectral\ rank\,4}=\int W\,\mathbb E_u\,p(A+\eta E(u)).
\]
A uniform original relative pressure bound for this single adaptive spectral detector would imply the required tightness at zero and an actual fixed-\(\kappa\), then \(\kappa\downarrow0\) small-error limit. That pressure estimate remains open. The full Pf ratio (including possible second coefficient) is used; a linear derivative alone need not see a near imaginary singular channel.

No construction or B08.5 gate is concluded.


## Exact bare zero modes can be harmless: same-history topological Schur capture

On a genuine field write \(Z=\ker D\), \(Z^\perp=H\), \(D_H=D|_H\), \(U=Q|_Z\), \(Q_H=Q|_H\), and assume the true nonzero \(D\) has \(\sigma_{\min}(D_H)\ge\lambda/b\) and the actual \(U\) is injective with \(\sigma_{\min}(U)\ge\mu>0\). For \(Z=0\) omit the zero-space factors. The simultaneous original soft data are
\[
 M=I+\alpha Q_H D_H^{-1}Q_H^\dagger,\qquad K=U^\dagger M^{-1}U .
\]
They do not require trivial topology. Normal GW gives \(\operatorname{Re}D_H^{-1}=I_H\), so \(\operatorname{Re} M\succeq I\), \(\|M\|\le1+C/\lambda\), and \(\operatorname{Re}K\succeq (\mu/\|M\|)^2 I_Z\). If \(A x=f\), \(y=Qx\), exact projection gives
\[
 \begin{aligned}
 x_H&=D_H^{-1}(f_H-\alpha Q_H^\dagger y),\\
 My&=U x_Z+Q_H D_H^{-1}f_H,\qquad
 \alpha U^\dagger y=f_Z,\\
 Kx_Z&=\alpha^{-1}f_Z-U^\dagger M^{-1}Q_H D_H^{-1}f_H .
 \end{aligned}
\]
The inequality \(\|M^{-1}U K^{-1}\|^2\le\|K^{-1}\|\) follows from \(M^{-1\dagger}M^{-1}\preceq\operatorname{Re}M^{-1}\), then multiplying by \(U K^{-1}\). These formulas show \(\|A^{-1}\|\le C b(1+\lambda^{-1})^3/\mu^2\). A block determinant of the same system gives the exact factorization
\[
 \det A=\det D_H\,\det M\,\alpha^{\dim Z}\det K .
\]
For example augment by the coarse variable \(y\), eliminate \(D_H\), and then Schur-complement the remaining \(M\); there is no inversion on \(Z\). Thus bare exact zero slots can leave the original physical pivot well conditioned if their actual coarse capture is quantitatively bounded and the nonzero spectral window is regular. The tapered diagnostic on original \(A\) distinguishes this behavior; a criterion framed as “bare \(D\) has no deeply soft modes” would miss it. No positive probability of these two original spectral conditions is assumed here.

The accompanying algebra replay gives 463,001 exact original-pivot and Schur-determinant identities, including 294 regular nonnormal pivots with exact bare \(D\) zero slots. The norm, cofactor tail, and topological Schur estimates are analytic.
