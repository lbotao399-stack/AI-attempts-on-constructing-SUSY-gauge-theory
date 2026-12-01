# Polynomial local Casimir moments of the full physical thermal Wilson transfer

Dot, Direct Ward lane. Original negative-mass Wilson–Majorana family, complete spin, color, fermion occupations and gauge projection. This estimates localized kinetic weights in the actual positive transfer representation of the signed thermal theory. It does not compare to a positive Pfaffian law or claim a negative Ward endpoint.

Use the original/cut comparison from the companion [finite-link proof](finite_mass_link_cut_gate.md), in the common kinetic-centered frame:
\[
 aY\preceq X\preceq bY,\quad
 X=\widetilde T,\ Y=\widetilde T_{\rm cut},\quad
 a=e^{-8\beta s}D^{-s},\ b=D^s,\ D=8^{12}e^{6/\alpha},
 \quad\alpha=2591/2592 .
\]
The cut for a fixed finite set \(S\) of \(s\) spatial links removes their spatial fermion hopping blocks and any spatial plaquettes incident to them in the auxiliary multiplication only. Every heat factor and every Gauss constraint is kept. All comparisons are on the complete physical Hilbert space, with the original antiperiodic thermal trace. Assume \(N\ge36\), \(3\mid N\), \(\beta\ge4\), \(-1/2592\le m\le0\).

For each \(e\in S\), put \(C_e=-\sum_a(X_e^a)^2\), the one-link Casimir with eigenvalue \(\ell_e(\ell_e+2)/4\). Fix integer \(k\ge0\), and write
\[
 R=\prod_{e\in S}(1+C_e)^k,\qquad
 J_0=\lceil3\beta\rceil+256+64(k+1)^2,\qquad
 J=J_0+N^3+24s(k+1)(J_0+2).
\]
Then on the **uncut original theory**,
\[
 \boxed{\frac{\operatorname{Tr}_{\rm phys}(R\,\widetilde T^N)}
                    {\operatorname{Tr}_{\rm phys}\widetilde T^N}
 \le 2\,e^{8\beta s} D^{2s} (J+2)^{2ks}.} \tag{1}
\]
For \(s=0\), \(R=I\) and the left side is exactly \(1\); the argument below treats \(s\ge1\).
The numerator means the increasing limit of positive bounded form compressions of \(R\), not a transfer power order assumption. For fixed \(k,s\) and \(\beta=4\log N\) the right side is polynomial in \(N\), not exponential in the volume. For example the coarse power is \(N^{32s+6ks}\) times a constant depending only on \(k,s\). The trace denominator is the original \(Z_N\).

## 1. A trace inequality for noncommuting uncut transfer

For bounded \(R\ge0\) first, Schatten Hölder gives
\[
 \operatorname{Tr}(R X^N)
 =\operatorname{Tr}(X^{N-1}X^{1/2}R X^{1/2})
 \le (\operatorname{Tr}X^N)^{(N-1)/N}
       \{\operatorname{Tr}[(R^{1/2} X R^{1/2})^N]\}^{1/N}.
\]
The equality of the nonzero spectra of \(X^{1/2} R X^{1/2}\) and \(R^{1/2}X R^{1/2}\) is the exact product-and-adjoint identity. Since \(X\) need not commute with \(R\), only the sandwich order \(R^{1/2} X R^{1/2}\preceq bR^{1/2}Y R^{1/2}\) is used, followed by scalar eigenvalue min–max in each trace. The cut \(Y\) commutes with all active \(C_e\). Thus
\[
 \frac{\operatorname{Tr}(R X^N)}{\operatorname{Tr}X^N}
 \le\frac b a\left[\frac{\operatorname{Tr}(R^N Y^N)}
                                  {\operatorname{Tr}Y^N}\right]^{1/N}.
 \tag{2}
\]
For unbounded \(R\) replace \(R\) by \(\min(R,L)\) and pass by monotone convergence. All weights are on the physical invariant subspace; the Casimirs commute with every endpoint gauge transformation and the full Gauss projection.

## 2. Charge ratio on the cut exterior and why its volume loss is harmless here

The exact cut partition is the active-link Peter–Weyl sum
\[
 Z_Y=\sum_{\ell}\left[\prod_{e\in S}\lambda_{\ell_e}(\beta)^N\right] Z_{\rm ext}(\ell;m)
\]
with exterior trace in the full charge sector obtained by attaching \(V_{\ell_e}\otimes V_{\ell_e}^*\) at the two ends of each active link. At \(m=0\) the exterior fixed-holonomy trace before this character projection is nonnegative. Indeed, with masked spatial shifts still contractions, the Wilson matrix for any fixed seam holonomy is strictly accretive at every positive mass. Its oriented Pfaffian is real and positive by a continuous hopping deformation from the positive on-site operator, and nonnegative at zero mass by continuity. The exterior Wilson terms all have positive scalar weights. The same canonical coherent trace construction applies with the link mask: the full temporal overlap is unchanged and only those spatial quadratic terms are set to zero. Thus the character bound gives \(Z_{\rm ext}(\ell;0)\le\prod_e(\ell_e+1)^2 Z_{\rm ext}(0;0)\) before any comparison at \(m<0\). It requires no sign claim for the negative-mass fixed-holonomy trace.

For negative mass the [canonical mass sandwich of the original signed transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d2c5de6e57f84328261c47aefac4ae17a6a7fb/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md), equations (1)–(7), also works with the mask: the unchanged bounds \(b_0\succeq I\), positive thermal overlap and mass-independent pairing give \(\alpha^{6N^3}F_0\preceq F_m\preceq F_0\) on every full occupation sector. It follows via exact scalar eigenvalue traces that
\[
 Z_{\rm ext}(\ell;m)\le \alpha^{-6N^4}\prod_e(\ell_e+1)^2 Z_{\rm ext}(0;m).
 \tag{3}
\]
This is deliberately the **volume-lossy** bound, not a new dimension-only negative-mass result. We will spend it only above \(\ell\sim N^3\), not on every state.

Let \(r_\ell=(1+\ell(\ell+2)/4)^k\le(\ell+2)^{2k}\). The exact positive Wilson Bessel series gives
\[
 \lambda_\ell/\lambda_0\le\min\{1,(\beta/2)^\ell/(\ell+1)!\}
 \le 2^{-\ell}\quad(\ell\ge3\beta),
\]
using the dimension-normalized character bound for the first term, the consecutive I-Bessel positive-series ratio for the factorial estimate, and \(\ell!\ge(\ell/e)^\ell\), \(e<3\), for the high index. Also \(\log_2(\ell+2)\le2\sqrt\ell\) for \(\ell\ge256\); hence for \(\ell\ge J_0\),
\[
 r_\ell(\lambda_\ell/\lambda_0)\le 2^{-\ell/2},\qquad
 (\ell+1)^2\le 2^{\ell/4}.
\]
For any \(A\ge J_0\), this implies
\[
 \sum_{\ell\ge A}(\ell+1)^2[r_\ell(\lambda_\ell/\lambda_0)]^N
 \le 2\,2^{-N A/3},\qquad
 \sum_{\ell\ge0}(\ell+1)^2[r_\ell(\lambda_\ell/\lambda_0)]^N
 \le 2(J_0+2)^{3+2kN}.
\]
In the normalized cut expectation of \(R^N\), on the region every active index is \(<J\), use \(R^N\le(J+2)^{2ksN}\) in its **actual normalized probability**, with no charge loss at all. In the complementary region bound the numerator using (3), a union bound on the exceeding active link, and the lower denominator \(\lambda_0^{Ns} Z_{\rm ext}(0;m)\). The resulting upper bound for that high-index contribution is
\[
 \alpha^{-6N^4} s\,2^s\,2^{-NJ/3}
       (J_0+2)^{(s-1)(3+2kN)}<1 .
\]
For the last strict inequality, \(-6\log\alpha\le 12/2592\), \(\log 2>1/2\), \(\log(J_0+2)\le J_0+2\), \(3+2kN\le(2k+1)N\), and \(\log(s2^s)\le2s\). The \(N^3\) part of \(J\) alone controls the volume exponent, and its \(24s(k+1)(J_0+2)\) part bounds the other factors. Thus the cut expectation to the \(1/N\) power is at most \(2(J+2)^{2ks}\). Apply (2) to obtain (1).

## 3. Scope and use in the original Ward problem

For localized gauge multiplication operators, (1) evaluates the polynomial local representation moments needed for a relative kinetic half-power \(K^{-1/2} O K^{1/2}\): spectator link eigenvalues cancel and fixed tensor-product overlaps only shift finitely many active indices. This result, unlike the coefficient proof's pure-gauge trace calculation, uses the **full signed physical theory** through its exact positive transfer and never replaces \(Z_N\) by the auxiliary positive comparison \(Z_*\).

It is not yet a complete current estimate: the physical canonical electric and fermionic source insertions have \(F_m^{\rm can}\) dressing and products of differentiated factors. Their relative gauge-harmonic tails, the long propagated current-normalized comparison, and the sign itself remain to be proved. In particular a bound on \(\operatorname{Tr}_{\rm phys}(R\widetilde T^N)/Z_N\) must not be divided by a bare-scale replacement for \(c_2(t)\) or claimed to decide \(P\). The next concrete gate is a complete charged spinor relative form \(K^{-1/2}(M^{-1} O_\chi M)K^{1/2}\) for the actual clover/current and derivative mark, with controlled weighted tails in exactly (1). No scored leaf or regulator prescription is changed.
