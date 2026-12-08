# Native Ward slope: temporal phase removes every repeated quartet factor

Use the full AP overlap isometry donor, literal \(D_m=D+m(I-D)\), and unchanged gauge, collar and Pfaffian law. This note concerns the off-contact part of the already aligned original \(t_s=t\pm1\) odd slope, not the whole Ward sign. Use the local clover endpoint rows (including their actual gauge coefficients) appearing in the native slope formula. The phase below changes neither row nor gauge history.

Let \(B=D^\dagger D\), \(z=m^2\), \(A=z+(1-z)B\), and \(Q_m=S_m^\dagger S_m=(I-B)A^{-1}\), where \(S_m=(1-D)D_m^{-1}\). Set \(V_q(x)=e^{iqx_4}\), \(q=2\pi/N\). This multiplication preserves the AP boundary condition and commutes with the local charge-conjugation matrix. For source and sink rows supported at \(0,t_s\), respectively,
\[
 (e^{iqt_s}-1)\,h_{t_s}Q_m C^{-1}h_0^T
 =h_{t_s}[V_q,Q_m]C^{-1}h_0^T.
\]
This is true separately for each literal row, hence for their original linear combination, with its original normalization. The factor is bounded away from zero uniformly at the native clock \(t=N/3\), \(N\ge36\). Contact contributions supported at equal times vanish at these clocks; the identity does not drop any separated insertion or assert a new mass/source convention.

For \(0<m<1\), \(Q_m=(A^{-1}-I)/(1-z)\), so exactly
\[
 [V_q,Q_m]=-A^{-1}[V_q,B]A^{-1},\qquad
 [V_q,B]=[V_q,D^\dagger]D+D^\dagger[V_q,D].
\]
The true overlap locality estimate gives \(\|[V_q,D]\|\le C|q|\) by a row and column sum of exponentially decaying matrix elements times the shortest temporal displacement. The AP seam is respected by the periodic phase. Let \(P_j\) be a reducing quartet block for the normal \(D\), with \(B=\lambda_j I\) there, \(u_j=z+(1-z)\lambda_j\). Degenerate blocks can be split respecting the exact real/quaternion multiplets; the estimates use block ranks at most four. In particular
\[
 P_j[V_q,Q_m]P_k
 =\left(\frac{1-\lambda_k}{u_k}-\frac{1-\lambda_j}{u_j}\right)P_j V_q P_k .
\]
This vanishes whenever \(\lambda_j=\lambda_k\), **including the two opposite complex eigenbranches of every physical quartet**, and all exact-zero-to-exact-zero blocks. In contrast, for the auxiliary first-order resolvent \(S_m\), the opposite branches have different phases. The two statements cannot be exchanged.

A cutoff split isolates the only place that needs a two-quartet pressure. For \(0<\rho<1/2\) use \(P_s=1_{B<\rho^2}\), \(P_h=I-P_s\), \(0<z\le1/2\). For blocks with one hard endpoint, apply trace-ideal Hölder to \(P_h[V_q,Q_m]\) and \(P_s[V_q,Q_m]P_h\), using \(\|P_h A^{-1}\|\le2\rho^{-2}\). Their combined trace norm is at most \(C|q|\rho^{-2}\operatorname{Tr} A^{-1}\). Moreover
\[
  \mathbb E_m\operatorname{Tr} A^{-1}
  =12V+4(1-z)\,\frac{\partial_z Z(z)}{Z(z)},
\]
because \(u_j^{-1}=1+(1-z)(1-\lambda_j)/u_j\), the rank is four for every nonunit contributing quartet, and the unit sector has \(u=1\). On soft-soft blocks the product rule and normality give \(\|P_j[V_q,B]P_k\|_1\le C|q|(\sqrt{\lambda_j}+\sqrt{\lambda_k})\le C|q|\rho\). With the diagonal blocks identically zero, triangle inequality and the exact Pfaffian factors imply
\[
 \mathbb E_m\|[V_q,Q_m]\|_1
 \le C|q|\left[
 \rho^{-2}\!\left(V+\frac{\partial_z Z}{Z}\right)
 +\frac{\rho}{Z}\int W
    \sum_{\substack{j\ne k\\\lambda_j,\lambda_k<\rho^2}}
    \prod_{\ell\ne j,k}u_\ell\,dU
 \right].
\]
The ordered soft sum is bounded by \((1-\rho^2)^{-2}\partial_z^2 Z\), but retaining it isolates the physical two-soft sector. Both bounds are estimates under the original law; no product law for the marked coefficients was used. The power of \(\rho\) in the double-soft term comes from the donor product rule, not from any uniform phase claim for individual low eigenstates.

At fixed cutoff, the raw Pfaffian-weighted \(Q_m\) converges to the regular insertion on the invertible sector and to \(p_{\rm red}P_{\ker D}\) on corank four, with no contribution on higher corank. This is dominated convergence: the trace of the nonnegative operator \(p_m Q_m\) is bounded by \(4\) times the number of contributing quartets, since each term cancels one \(u_j\). Multiplication by the original bounded local rows and the phase preserves the argument. Thus the massless projection is not discarded by the split. The cutoff-dependent pressure estimates and comparison with the lower native current signal needed to close the signed Ward gate remain open.
