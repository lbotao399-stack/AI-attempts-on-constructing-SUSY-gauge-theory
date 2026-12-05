# Nonstatic seam anisotropy can select the AP resonance under the true canonical top law

This is a sharp failure of deducing a conditional canonical lower from strong local admissibility. It uses actual compact SU(2) conditioned seam variables, nonzero spatial curvature, genuine time dependence, original antiperiodic adjoint overlap and fixed physical terminal resolution. It is not a statement about the ambient probability of these conditioned fields. All denominators below use the repository's exact positive finite contact
\[
 T_b=c_b^{r/2}\operatorname{Pf}(C[D+tP_b]),\quad
 t=(bc_b)^{-1},\quad c_b=(1-b^{-1})/2,\quad P_b=Q_b^\dagger Q_b,
\]
\(b=N/M_t\), r fixed. Use the original positive real convention where applicable; the vanishing bound even uses absolute fine Pf.

## Actual weak nonstatic seam selecting the critical holonomy

In temporal tree gauge keep the \(N^3\) wraps \(g_x=\Omega\) as the root angular variable by conditioning their relative variables to identity. This is the exact compact conditional Haar coordinate from ADJOINT_OVERLAP_COMPACT_WILSON_HARMONIC_SEAM_GRAM.md; a weak spatial frame suffices, and no further spatial gauge is required. Put the spatial links
\[
 V_1(t,x)=e^{i\epsilon_N f(x_2/N)\sigma_3/N},\quad
 V_2(t,x)=e^{i\eta_N k(x_3/N)v(t/(N-1))\sigma_1/N},\quad V_3=I .
\]
Choose bounded smooth nonconstant positive f,k, and smooth real \(v(0)=-1,v(1)=1\) with a zero in the interior. These links are genuinely nonstatic (the magnetic magnitude varies in time) and generally noncommuting and spatially nonflat. Take \(\epsilon_N=(\log N)^{-1/4}\), \(\eta_N=(\log N)^{-3/8}\); constants can be included without changing the conclusion. Their interior temporal and spatial plaquette deviations are \(O(\epsilon_N/N^2)\) (a commutator contributes \(O(\epsilon_N\eta_N/N^2)\)). The seam variables are \(A=V(0),B=V(N-1)\); in direction 1 their vectors coincide and are Cartan, and in direction 2 they are equal and opposite along \(e_1\). Thus the exact Wilson seam Gram is
\[
 K=\lambda_3 e_3e_3^T-\lambda_1 e_1e_1^T,\qquad
 \lambda_3\asymp N\epsilon_N^2,\quad \lambda_1\asymp N\eta_N^2.
\]
The Wilson density at fixed other links consequently is proportional to \(\exp[\beta(\lambda_3 R_{33}-\lambda_1 R_{11})]\) under actual normalized SU(2) Haar. Its unique adjoint maximizer is \(R_*=\operatorname{diag}(-1,-1,1)\), lifted by \(\Omega_*=\pm i\sigma_3\). This is exactly the AP-resonant charged temporal holonomy. At these maximizers every seam plaquette is exactly identity, since the rotation sends \(A_e\) to \(B_e\). All candidates remain in any standard fixed admissibility plateau at large cutoff: seam plaquette deviations are bounded by \(C\epsilon_N/N\) uniformly in \(\Omega\). Thus a usual local collar may be taken identically one along this family; it is not doing the angular selection artificially.

The exact angular action deficit is
\[
 \Delta E(R)=\lambda_3(1-R_{33})+\lambda_1(1+R_{11}).
\]
For the adjoint matrix distance \(d=\|R-R_*\|_F\), it lies between \(c\lambda_{\min}d^2\) and \(C\lambda_{\max}d^2\). Indeed those two terms are squared displacements on the two fixed orthogonal axes; the displacement on the third axis is bounded by their sum via the cross product. This proves concentration around the AP-resonant axis **and phase**, unlike the earlier rank-one Gram which left phase Haar.

## Genuine top weight estimates; no leading pressure matching assumed

For every \(\Omega\), gauge spread the temporal holonomy uniformly (a choice of bounded logarithm suffices) while keeping the actual adjoint AP identifications. All links become \(I+O(N^{-1})\) and have \(\operatorname{TV}(a)\le C N^2\) for their true weak link logarithms: bulk spatial/temporal variation is \(O(N^{-2})\), and any wrap gauge jump costs \(O(N^{-1})\) on \(O(N^3)\) links. Thus the direct physical-scale capped pressure bound of ADJOINT_OVERLAP_WEAK_TV_PRESSURE_FULL_RANK_ONE_COSET.md applies uniformly:
\[
 e^{-CN}\widetilde F_* \le\widetilde F_\mu(\Omega)\le e^{CN}\widetilde F_*,\qquad
 \mu=L_0/N.
\]
Here \(\widetilde F_*\) is the single free AP reference capped Pf, not the raw Pf at the resonant holonomy. The overlap Wilson gap and \(C(1+Ns)^4\) actual fine singular count follow from the same weak gauge norm comparison. The exact canonical shift always obeys \(T_b(\Omega)\le C\widetilde F_\mu(\Omega)\), retaining the actual rank-r P_b contact. We next prove a matching lower close to \(\Omega_*\), in spite of the raw massless zero.

For the **flat** spatial field at holonomy \(\Omega_*\), call the actual operators \(D_*,Q_*,P_*\). As shown in ADJOINT_OVERLAP_AP_FLAT_TORON_TOP_LOWER_OBSTRUCTION.md, its eight charged AP-canceling zero modes lie in \(\operatorname{ran}Q_*^\dagger\), and \(P_*\) leaves their subspace and complement invariant. On the zero subspace \(D_*+tP_*=tI\). On the complement \(D_*\) has genuine other-mode gap \(c/N\), and its inverse has real part identity by the overlap circle. The Woodbury inverse formula after the positive semidefinite rank-r update then has norm at most \(CN\): the inverse of \(I+tQ_*D_*^{-1}Q_*^\dagger\) on that complement has norm at most 1 by accretivity, and \(t\|D_*^{-1}\|^2=O(N)\). Thus \(\|(D_*+tP_*)^{-1}\|\le CN\) across both subspaces.

If \(d=\|R_\Omega-R_*\|_F\) is small, work on the corresponding nearby lift of \(\Omega_*\) (the adjoint is center blind). Uniform temporal gauge and the weak spatial amplitude give \(\|D-D_*\|\le C(\epsilon_N+d)/N\) by the true Wilson gap/overlap resolvent. The actual normalized rooted operators satisfy \(\|Q_b-Q_*\|\le C(\epsilon_N+d)\): each fine link differs by \(O((\epsilon_N+d)/N)\), actual unitary path products telescope over \(O(b)\) length, and disjoint normalized cells give this bound in operator norm by the row Cauchy--Schwarz estimate. Then \(\|(D+tP_b)-(D_*+tP_*)\|\le C(\epsilon_N+d)/N\). On a fixed small ball and at large N, resolvent stability gives \(\|(D+tP_b)^{-1}\|\le C'N\).

This last fact implies \(T_b(\Omega)\ge c\widetilde F_\mu(\Omega)\) on the ball, **with no raw fine lower**. With singular capped \(\widetilde D\), let \(M=(D+tP_b)\widetilde D^{-1}\). Exact SVD and the 4D fine count give
\[
 \|M-I\|_1\le\sum_j(1-s_j/\widetilde s_j)+rt/\mu\le C
\]
by dyadic shells and cap exponent \(2m>4\), including the O(1) modes at \(s=0\). Also \(\|M^{-1}\|\le1+(\mu+t)\|(D+tP_b)^{-1}\|\le C\), since \(\|\widetilde D-D\|\le\mu\). Hence \(\|M^{-1}-I\|_1\le C\), so \(|\det M|\ge e^{-C}\) by the determinant-near-identity singular-value bound applied to its inverse. Retain the true fixed-rank prefactor \(c_b^{r/2}\). This proves the claimed terminal lower and avoids treating the resonant vacuum as a reference density.

## Top concentration and zero limiting canonical partition ratio

Choose \(\delta_N=(\log N)^{-1/16}\) and compare the outer set \(d>\delta_N\) to an inner angular ball of radius \(r_N=c_0\delta_N\sqrt{\lambda_{\min}/\lambda_{\max}}\), choosing fixed c0 so its largest Wilson deficit is less than half the outer deficit. Both balls are centered on the two center-equivalent lifts of \(R_*\). Haar volume of the inner ball is comparable to \(r_N^3\); \(r_N^{-3}\) is only a power of log N. The actual preceding top upper and lower give
\[
 \Pr_{\rm top}\{d>\delta_N\}\le
 C r_N^{-3}\exp(2CN-c\beta\lambda_{\min}\delta_N^2)\longrightarrow0 ,
\]
since \(\beta\asymp\log N\) yields \(\beta\lambda_{\min}\delta_N^2\asymp N(\log N)^{1/8}\). This is the probability in the **true canonical top** law, not the base Wilson law.

On \(d\le\delta_N\), plug the same perturbation bounds into the exact canonical terminal Schur formula \(D_b=c_b^{-1}(I-tQ_b(D+tP_b)^{-1}Q_b^\dagger)\). The resolvent identity gives \(\|D_b-D_{b,*}\|\le C(\epsilon_N+\delta_N)\) on the same labeled terminal space. At the flat resonance \(D_{b,*}Q_*v=0\) for all eight charged fine zero modes, directly from \((D_*+tP_*)v=t v\); their Q images are orthonormal. Thus eight true singular values of \(D_b\) are \(O(\epsilon_N+\delta_N)\); the other singular values have the universal canonical bound. The actual Gaussian identity therefore gives
\[
 \frac{|\operatorname{Pf}(CD)|}{T_b}=|\operatorname{Pf}(CD_b)|
 \le C(\epsilon_N+\delta_N)^4
\]
on this ball. On its complement the uniform canonical norm bound gives a fixed pointwise upper (and at a top zero the fine raw coefficient is zero). It follows that
\[
 \frac{\left|\int\operatorname{Pf}(CD)\,dW_{\rm ang}\right|}
 {\int T_b\,dW_{\rm ang}}
 \le C(\epsilon_N+\delta_N)^4+o(1)\longrightarrow0.
\]
Here \(dW_{\rm ang}\) is exactly the original Wilson angular weight at the conditioned spatial/relative wraps; all canonical Pf, source, Gaussian-contact and AP factors are intact. In particular this conditioned sequence lacks a cutoff-uniform retained spectral good event under its own actual top law. This is not merely a pointwise exceptional toron or a rank-one no-Haar example: its honest nonstatic seam anisotropy selects that resonance in the true top-weighted conditional measure despite uniformly excellent local admissibility. At each finite cutoff the counterexample persists on some open neighborhood of the conditioned data by continuity; there is no claim those neighborhoods have significant ambient probability, and no negative statement on the ambient integrated C14 bound or score.
