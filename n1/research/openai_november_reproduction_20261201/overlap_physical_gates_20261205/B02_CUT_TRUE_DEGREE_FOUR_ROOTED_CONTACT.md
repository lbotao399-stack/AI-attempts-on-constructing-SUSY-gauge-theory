# One-cut charged B02 source: a uniform Gram bound by one positive rooted pressure

Use the actual original admitted AP overlap and the fixed finite cut-support Haar insertion from the two prior cut packets. Write \(D,D'\) for the incoming and outgoing massless overlaps on the same history and \(P\) for the gauge-covariant projection of the unchanged selected original positive-half chiral rows. Fix the actual physical strength \(\xi_b\) in this original contact-subtracted chart. The index insertion image has index \(+4\) (or use the reflected chirality and \(-4\)). This statement imposes no condition on an incoming small singular value, outgoing nonzero gap, or weighted inverse price.

## Original Wilson sign difference and a true cutoff-independent factor

Let \(S\) denote the endpoints of the fixed finite cut patch, and \(J\) multiplication by \(e^{-\kappa d(x,S)}\) with \(\kappa>0\) fixed small enough. The signed Wilson resolvent construction on the true gap gives \(D'-D=J K J\), where
\[
 \|K(x,y)\|\le C_R e^{-c_R(d(x,S)+d(y,S))},\qquad \|K\|_{\rm HS}\le C_R.
\]
Constants may depend on the once-fixed patch but not the cutoff, rough exterior, or original AP seam. This bound is uniform for all admitted local completions: \((H'-H)\) is supported on the actual finite marked endpoints, and the fixed-contour Wilson resolvents have uniformly exponentially decaying kernels by conjugation with site distance weights. \(J\) is real spin/color scalar and the auxiliary contact \(J^2\) is positive and compatible with the original \(C,\Gamma,\mathcal J\).

For any \(t\ge0\), let \(A=D+tP\). First if necessary add a common small \(\delta I\) to both \(D\) and \(D'\). Invertibility and accretivity at \(\delta>0\) are automatic, and \(X=J A^{-1}J\) is accretive since \(\Re A^{-1}=A^{-*}(\Re A)A^{-1}\ge0\). The determinant lemma and the **rectangular Gram inequality** give
\[
\begin{aligned}
 |\det(A+JKJ)|&=|\det A|\,|\det(1+KX)|,\\
 |\det(1+KX)|^2
 &\le \det(1+KK^\dagger)\det(1+X^\dagger X)
 \le \det(1+KK^\dagger)|\det(1+X)|^2 .
\end{aligned}
\]
For the first inequality apply exterior-power Cauchy–Schwarz to the rows of \([1,K]\) and columns of \([1,X]^T\); the two Gram matrices are exactly the displayed positive factors. The second uses
\((1+X)^\dagger(1+X)=1+X^\dagger X+2\Re X\ge 1+X^\dagger X\)
and positive determinant monotonicity. Finally \(\det(1+KK^\dagger)^{1/4}\le e^{\|K\|_{\rm HS}^2/4}\le C_R\).

Using the actual positive Pfaffian orientation for \(D+tP\), \(D'+tP\), and \(D+tP+J^2\), taking the determinant half-root proves
\[
 \boxed{\quad
  \operatorname{Pf}(C[D'+tP])
  \le C_R\,\operatorname{Pf}(C[D+tP+J^2]).
 \quad}
\]
Positive contact preserves the required skew and reality identities, and for \(\delta>0\) strict accretivity prevents sign change along its coupling strengths. Let \(\delta\downarrow0\) in the actual Pfaffian polynomials. Thus this estimate keeps exact zero fibers and uses neither the outgoing zero Pfaffian as denominator nor a cutoff-dependent effective rank. Both normalized source and auxiliary density use their original Gaussian orientation; the auxiliary contact is only an estimating numerator.

## Actual normalized image source with a single explicit rooted pressure

On the charged image, write \(F'_4\) for the original centered pure chiral four-row coefficient before the physical pair strength. If the outgoing kernel has additional modes, this coefficient is zero. If it has exactly four desired chiral modes, the accepted exact chiral identity gives
\[
 \operatorname{Pf}(C[D'+tP])=t^2(1+t)^{(\operatorname{rank}P-4)/2}F'_4 .
\]
Hence \(\xi_b^2F'_4\le\operatorname{Pf}(C[D'+\xi_b P])\) on this chart. Apply the same true conditional Haar-preserving finite cut insertion \(\mathscr I_R\) as in the previous packet. On a locally weak admitted incoming set \(\mathcal E\) of invertible original vacuum fields the original Wilson/collar gauge ratio is \(\le C_R e^{-a_R\beta}\), with a fixed positive \(a_R\) from the cut template. We obtain the actual relative pressure comparison
\[
 \frac{1}{Z_0}\int_{\mathscr I_R(\mathcal E)}
                  \xi_b^2 F'_4\,d\mu_g
 \le C_R e^{-a_R\beta}\,
       \frac{\int_{\mathcal E}
               \operatorname{Pf}(C[D+\xi_b P+J^2])\,d\mu_g}{Z_0}.
\]
Thus on this image an upper bound \(o(N^{4a_R})\) on the **single true incoming rooted positive pressure** on the right suffices for vanishing original exceptional-source weight. There is no inverse-price truncation, moving outgoing mass, or fictitious outgoing vacuum. The rooted pressure can retain the localized \(J^2\) and the actual macroscopic source projection \(P\) in the same gauge history; it cannot be replaced by either independent averages or a free Pfaffian. This exact inequality is one-sided and does not show the rooted pressure condition, an ambient charged lower, or full B02.

## A genuine AP obstruction to a pointwise or first-order price proof

Even omitting \(P\), the one-parameter rooted pressure ratio
\(R_U(z)=\operatorname{Pf}(C[D+zJ^2])/\operatorname{Pf}(CD)\)
on an invertible incoming history has first derivative
\[
 R_U'(0)=\tfrac12\operatorname{Re}\operatorname{Tr}(D^{-1}J^2)
        =\tfrac12\operatorname{Tr}J^2 .
\]
This uses the exact GW identity \(\Re D^{-1}=1\). The derivative is bounded independently of \(N\) because \(J\) is exponential around a fixed patch. But \(R_U(1)\) has **no** upper bound from weak plaquettes, even at fixed cutoff: take actual commuting flat temporal torons, with charged adjoint holonomy approaching exact cancellation of the original temporal AP shift and spatial shifts zero. At the resonance, there are genuine charged zero modes. Approaching along nearby nonresonant holonomies from invertible fields, the denominator tends to zero. The numerator tends to a strictly positive Pfaffian even precisely at resonance, since \(J^2>0\) on the finite lattice makes the true contact strictly accretive. All original gauge plaquettes on this entire family are identity, and the first derivative remains the same on the approaching invertible fields. One could also take a fixed single-site detector covering the charged colors and both spin chiralities, which is injective on these constant-modulus charged plane waves.

This is not an assertion about the vacuum-weighted prevalence of the toron family. Its implication is only that a uniform pointwise bounded-contact claim or a first-order-contact estimate cannot establish the required rooted pressure. Higher raw contact coefficients in the true incoming law, or an alternative signed cancellation involving both original reflected rows, must be controlled. No score change.

## Stronger bound: retain only the genuine degree-four incoming contact coefficient

The entire pressure in the preceding sufficient bound is unnecessary. At each field decompose the actual finite-rank chiral \(P\) into orthogonal quaternionic lines \(P_i\) of complex rank two. Each variable \(t_i\) in \(\operatorname{Pf}(C[D_\star+\sum_i t_iP_i])\) is multiaffine, since \(\lambda^TCP_i\lambda/2\) is a single decomposable Grassmann two-form. This identity is pointwise and summing its coefficients is independent of choices of a line basis. On the actual index-four outgoing chart, source degrees zero and two vanish by saturation. For each \(i<j\),
\[
 \operatorname{Pf}(C[D'+t(P_i+P_j)])=t^2 F'_{ij},
 \qquad F'_4=\sum_{i<j}F'_{ij}.
\]
The first equality also includes outgoing kernel dimension greater than four, in which case both sides vanish. Apply the uniform comparison to each projection \(P_i+P_j\), divide by \(t^2\), and send \(t\to+\infty\). The sole surviving coefficient on the incoming side is its ordinary degree-two coefficient in the scalar variable. Sum over \(i<j\) using multiaffinity. This yields the sharper exact bound
\[
 \boxed{F'_4\le C_R [t^2]\operatorname{Pf}(C[D+J^2+tP]).}
\]
No gap or determinant-root sign changed in the limit. The original centered versus uncentered coefficient on the outgoing side makes no difference because all lower coefficients vanish. Although the estimating incoming degree-four coefficient includes its actual Gaussian contact contractions, it is not the whole partition, and no leading or linear rooted pressure term is used as a surrogate for the coefficient.

Write \(A_J=D+J^2\), \(p_J=\operatorname{Pf}(CA_J)\), and \(T=P A_J^{-1}P\) on the selected chiral source space. At fixed cutoff \(J^2>0\) and \(A_J\) is strictly accretive. \(\Gamma\)-Hermiticity makes \(T\) Hermitian and accretivity of the inverse makes it positive. Reality makes \(T\) quaternionic; let \(\{\mu_i\}\) denote its nonnegative eigenvalues counted once per quaternionic line. The exact determinant reduction is
\[
 [t^2]\operatorname{Pf}(C[A_J+tP])
   = p_J\, e_2(\{\mu_i\})
   =\frac{p_J}{8}\left[(\operatorname{Tr}_{\mathbb C}T)^2
                          -2\operatorname{Tr}_{\mathbb C}T^2\right].
\]
Indeed the ratio of Pfaffians is \(\det(1+tT)^{1/2}=\prod_i(1+t\mu_i)\) in the positive orientation. This is an explicit source-specific **positive rooted contact moment** in the same incoming history. Define \(\mathcal R_{4,R}(\mathcal E)=Z_0^{-1}\int_{\mathcal E}p_J e_2(\{\mu_i\})\,d\mu_g\). The improved true normalized image estimate is
\[
 \frac{\xi_b^2}{Z_0}\int_{\mathscr I_R(\mathcal E)}F'_4\,d\mu_g
 \le C_R\,\xi_b^2 e^{-a_R\beta}\,\mathcal R_{4,R}(\mathcal E).
\]
At \(\xi_b\asymp N^{-1}\) and \(\beta=4\log N\), the sufficient condition is \(\mathcal R_{4,R}(\mathcal E)=o(N^{2+4a_R})\) on the **actual** weak entering set (or truncated entering subset as stated). The winding link radius \(R\) is fixed before the cutoff; \(a_R\) can be taken of order \(R\), and all \(C_R\) are then fixed but may grow rapidly with \(R\). The condition is one-sided and not a necessary ambient estimate.

For comparison, for fixed-rank source projections supported entirely within graph distance \(\ell\) of the marked cut patch there is a deterministic upper reduction to the **zeroth** rooted pressure: \(\|T\|\le \|J^{-1}P\|^2\le e^{2\kappa\ell}\). To see it, for \(w=Pw\) let \(z=A_J^{-1}w\); then \(\|Jz\|^2\le\Re\langle w,z\rangle\le\|J^{-1}w\|\|Jz\|\). Because \(T\) is Hermitian on the one chiral source, this bounds its norm. Thus \(\mathcal R_{4,R}\le C_{\operatorname{rank}P}e^{4\kappa\ell} Z_0^{-1}\int_{\mathcal E}p_J\,d\mu_g\). For \(\ell=o(\beta)\) this is a subpolynomial prefactor, but such localization is **not** true for an original macroscopic terminal row in general. Those rows require the actual marked \(\mathcal R_{4,R}\) or an equivalent comparison under precisely its rooted \(p_J\) weight. Taking an unweighted vacuum mean of \(T\), or using the uniform first derivative of the unshifted pressure, would not bound this pressure. No estimate of \(\mathcal R_{4,R}\) on the entire actual weak entering set is proved here.


## The moderate and hard incoming spectra cost only a subpolynomial factor

On the invertible original entering set write \(K_0=D^{-1}-1\), an anti-Hermitian operator anticommuting with \(\Gamma\) and commuting with the spectral projections of \(|D|\). Put \(K_{\rm deep}=\mathbf1_{(0,\eta)}(|D|)K_0\), \(K_{\rm hard}=K_0-K_{\rm deep}\). For the positive contact \(W=J^2+\xi_bP\), let \(H=W(1+W)^{-1}\). The exact determinant identity is
\[
 \frac{\operatorname{Pf}(C[D+W])}{p_0}
 =\det(1+W)^{1/2}
    \left|\det[1+H^{1/2}K_0H^{1/2}]\right|^{1/2}.
\]
The symmetrization follows from the determinant lemma, zero eigenvalues of \(W\) being harmless. Both \(H^{1/2}K_{\rm deep}H^{1/2}\) and \(H^{1/2}K_{\rm hard}H^{1/2}\) are anti-Hermitian. The inverse of \(1+H^{1/2}K_{\rm deep}H^{1/2}\) is a contraction, and the hard factor has trace norm at most \(\|K_{\rm hard}\|\operatorname{Tr}H\le \eta^{-1}\operatorname{Tr}W\). Factoring the determinant and using \(|\det(1+L)|\le e^{\|L\|_1}\) gives
\[
 \frac{\operatorname{Pf}(C[D+W])}{p_0}
 \le e^{C_R(1+\eta^{-1})}\,
 \left|\det[1+H^{1/2}K_{\rm deep}H^{1/2}]\right|^{1/2}.
\]
Here \(\operatorname{Tr}W\le C_R+\xi_b\,\operatorname{rank}P\) is uniformly bounded for the original fixed-rank source, independently of gauge and cutoff. Choosing the existing rigorous \(\eta=\beta^{-1/24}\) yields a subpolynomial cutoff prefactor \(e^{o(\log N)}\); this uses no new Weyl theorem. Thus the same full-contact version of the charged chart bound also follows if
\(\mathbb E_{\nu_0}[\mathbf1_{\cal E}|\det(1+H^{1/2}K_{\rm deep}H^{1/2})|^{1/2}]=o(N^{4a_R-\epsilon})\) for some fixed \(\epsilon>0\). The determinant is the actual finite localized detector and actual \(P\) on the **same** deep spectral subspace; it is not a free or capped determinant and no bound on its expectation has been assumed. This alternative may cost the two explicit source powers in the sharp degree-four version, but isolates **all** remaining inverse difficulty below the already-controlled moderate window without a price event.
