# Rank-truncated physical pressure for the actual mixed-Weyl noise terminal

Take the actual positive ternary-noise terminal \(\tau P\), preserving the charge form and with \(P=P_++P_-\) as in the mixed-Weyl result. Here \(\tau=(bc_b)^{-1}\), \(\alpha=\tau/(1+\tau)=(bs_b)^{-1}\in(0,1)\), \(r=\operatorname{rank}P=2p\) in the full fine complex spin-color dimension \(n\), and \(Q=I-P\). Denote by \(\mathcal T_P\) the raw unmarked scalar in fixed Gaussian units:
\[
 \mathcal T_P(U)=\frac{\operatorname{Pf}(C(D+\tau P))}{(1+\tau)^{r/2}}\ge0.
\]
The nonnegative orientation, including singular configurations, was proved in the 12:42 packet. The regulating mass is not needed in the following comparison: the **auxiliary reference** \(D_\alpha=\alpha+(1-\alpha)D\) is everywhere invertible, and \(D+\tau I=(1+\tau)D_\alpha\).

The determinant lemma gives an exact, quotient-free reduction through singular fields:
\[
 \mathcal T_P(U)=|\operatorname{Pf}(C D_\alpha)|\,
       \big|\det\nolimits_{\operatorname{ran}Q}
               (Q D D_\alpha^{-1}Q)\big|^{1/2}.
\]
Indeed subtract \(\tau Q\) from \(D+\tau I\), restrict the determinant lemma to \(\operatorname{ran}Q\), and absorb \((1+\tau)^{n-r}\) into that restricted determinant. The identity \((1+\tau)[I-\tau(D+\tau I)^{-1}]=D D_\alpha^{-1}\) fixes the normalization; there is no ratio with a massless Pfaffian. This also proves \(\mathcal T_P\le|\operatorname{Pf}(C D_\alpha)|\) because \(D D_\alpha^{-1}\) is a contraction by the overlap spectral identity.

More importantly, let \(0\le s_1\le\cdots\le s_n\le1\) be the **full** singular list of \(D\), with two copies per skew pair, and \(s_{\alpha,i}=(\alpha^2+(1-\alpha^2)s_i^2)^{1/2}\). The \(n-r\) largest singular values of \(D D_\alpha^{-1}\) are \(s_i/s_{\alpha,i}\) for \(i>r\), by monotonicity; compression to \(Q\) cannot increase their exterior product. Filling the prefactor back in cancels the auxiliary mass from all these high factors:
\[
 0\le \mathcal T_P
 \le \left[\prod_{i\le r}s_{\alpha,i}\prod_{i>r}s_i\right]^{1/2}.
\]
The bound is valid for all projectors with this rank without assuming any lattice low-mode capture. For \(h>r\) it gives exact zero. Unlike the untruncated massive Pfaffian bound, only \(r\) singular values are penalized by the auxiliary mass; this does not reweight the original ultraviolet bulk by a scalar mass term.

For the earlier high-order same-history filter \(P_{\alpha,k}=\prod_i(s_i^{2k}+\alpha^{2k})^{1/(4k)}\), with \(k\ge1\),
\[
 \mathcal T_P\le
 P_{\alpha,k}\,
 \exp\left\{\frac14\sum_{i\le r}\log
   [1+\min((s_i/\alpha)^2,(\alpha/s_i)^2)]\right\}
 \le 2^{r(1-1/k)/4}P_{\alpha,k}.
\]
The convention is zero for the minimum if \(s_i=0\). Both displayed constants work: the first uses \((s_i^{2k}+\alpha^{2k})^{1/(2k)}\ge\max(s_i,\alpha)\); the second uses the sharp comparison of the two-dimensional \(\ell^2\) and \(\ell^{2k}\) norms. Thus the possible extra ratio price of soft replacement concentrates on retained-rank modes near the actual filter scale, rather than all ultraviolet modes. This holds for the true factor \(D_\alpha=\alpha+(1-\alpha)D\); an additive-mass formula with different volume factor would not yield the same statement.

After original gauge-fiber integration, on fixed finite **physical** volume at a fixed lower blocking scale \(ab\ge\ell\), the full coarse rank is bounded independently of the fine cutoff. A verified native unmarked pressure bound \(Z_{\alpha,k}/Z_0\) on that same fiber would therefore give a finite uniform upper bound on \(a_0=\int\mathcal T_P/Z_0\), complementing the already unconditional inverse and joint total-row-budget field/source domain. For growing physical volume or more general rank growth one needs the displayed spectral-band cost jointly in the original tilted gauge measure. The result neither supplies its physical magnitude nor replaces the conditional estimate by a global one. No local extensive norm or score credit.

The exact checker tests the unnormalized determinant identity after clearing denominators, including singular GW blocks, independent rotated real Weyl projectors, and complete/empty projectors. It also checks the sharp two-norm inequality on exact rational fixtures; these are algebraic tests, not a physical-gauge partition integration.

## Optional frame-sensitive leakage correction on the regular branch

For invertible \(D\), write \(H=D^\dagger D\), \(T=D D_\alpha^{-1}\), \(L=T^\dagger T\) and \(L_Q=QLQ|_{\operatorname{ran}Q}\). The following exact refinement retains the actual orientation of the retained frame:
\[
 \mathcal T_P
  =p_0\,
   \det\nolimits_{\operatorname{ran}P}\!\left[I+\alpha^2P(H^{-1}-I)P\right]^{1/4}
   \det\nolimits_{\operatorname{ran}Q}(I-\Lambda)^{1/4},\qquad
 \Lambda=L_Q^{-1/2}QT^\dagger P TQ L_Q^{-1/2}.
\]
Indeed the squared contraction determinant is \(\det_Q[(QTQ)^*(QTQ)] = \det_Q L_Q\,\det_Q(I-\Lambda)\), and Jacobi's complementary principal-minor identity gives \(\det_Q L_Q=\det L\,\det_P(PL^{-1}P)\). Combine \(|\mathrm{Pf}(CD_\alpha)|\det L^{1/4}=p_0\) with \(L^{-1}=I+\alpha^2(H^{-1}-I)\). The leakage \(\Lambda\) is positive and bounded by \(I\); its nonzero eigenvalues may be computed on the rank-\(r\) retained space rather than in the full complement. Dropping it yields a convenient frame-local resolvent-moment sufficient upper bound; treating it as one exactly loses a nonnegative determinant correction, including a cancellation that is exact for a same-Weyl regular scalar. No gauge-average comparison of those two factors is implied. Through actual zeros use the leading rank-truncated formula rather than separately continuing inverse-based factors.

Replay: 12,800 exact modular determinant case checks and 6,727 exact norm-comparison checks.
