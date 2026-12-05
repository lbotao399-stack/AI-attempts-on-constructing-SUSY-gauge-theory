# Literal-source weighted positive contact (no normalization of a tiny missed row)

Let the actual massless adjoint overlap \(D\) be invertible at first, \(G=D^{-1}=I+iK\), with \(K=K^\dagger\) odd for chirality and commuting with the actual Majorana antiunitary. Let \(P=Q_b^\dagger Q_b\), \(\tau=(bc_b)^{-1}\asymp a\) at fixed physical terminal resolution, and do not alter its actual top \(T_b=c_b^{r/2}p(D+\tau P)\). With \(p=\operatorname{Pf}(CD)\), write the stripped diagnostic for any compatible contact \(A\ge0\) as
\[
 F_A=\frac{p(D+A)}{p(D)\det(I+A)^{1/2}}.
\]
All contact operators here commute with chirality and the Majorana pairing. Factor \(D^{-1}(D+A)=I+A+iKA\) and use Sylvester. If \(W=A(I+A)^{-1}\), then \(F_A\) is the positive square root of \(\det(I+iW^{1/2}KW^{1/2})\), equivalently \(\prod_j(1+s_j^2)\) over the distinct quaternionically paired positive chiral singular modes of \(W^{1/2}KW^{1/2}\), counting quaternionic multiplicities.

For the actual literal fine source vectors \(u,v\), assume the original normalization gives \(\|u\|^2+\|v\|^2\le C a\) on the event of interest. Set \(w=(I-P)u\), \(z=(I-P)v\), or use \(w=(P_d-P)u\), \(z=(P_d-P)v\) after the earlier actual wavelet projection with separately controlled unresolved remainder. Instead of adding a projector at strength \(\tau\) on every new direction, put
\[
 A_+=\tau P+A_R,\qquad
 A_R=(\tau/a)\sum_{\omega\in{\cal O}(w,z)}|\omega\rangle\langle\omega|,
\]
where the finite list includes the chirality and Majorana orbits, with fixed repetitions as necessary. \(A_R\) acts in \(P^\perp\), is positive compatible and rank \(\le8\), and its size decreases with the actual missed vectors. The determinant's trivial factor differs from that of \(\tau P\) by \(\det(I+A_R)^{1/2}\), not by a fixed rank power. No physical denominator is changed.

Let \(W_+=A_+(I+A_+)^{-1}\), \(L_+\) the chiral off-diagonal block of \(W_+^{1/2}KW_+^{1/2}\), and \(L_0\) its \(P\) compression, which uses exactly \(W_0=\tau P/(1+\tau)\). Rectangular chiral compression interlaces the singular values. Keeping quaternionic pairs, the difference of products is at least the sum of individual monotone differences, so
\[
 \tfrac12(\|L_+\|_{\rm HS}^2-\|L_0\|_{\rm HS}^2)
 \le F_{A_+}-F_{\tau P}.
\]
The norm difference is the actual squared off-\(P\) block budget; no frame regularity is assumed. Each inserted vector has a controlled metric on this contact range: since \(A_R\ge(\tau/a)|w\rangle\langle w|\) and similarly for \(z\),
\[
 \|W_+^{-1/2}w\|^2\le a/\tau+\|w\|^2,\quad
 \|W_+^{-1/2}Pu\|^2=(1+\tau)\|Pu\|^2/\tau,
\]
and likewise for \(v\). Inverses on the augmented support are pseudoinverses. The elementary rank-one inequality is obtained by testing \(A_R^{+1/2}w\); the metric identity is \(W^+=A^++I_{\rm ran A}\). Thus all these metric norms are \(O(1)\), even when the physical missed row tends to zero or the augmented rank drops.

For the represented source pair \(u=Pu+w,\ v=Pv+z\), removing its \(P\) piece from the \(iK\) contraction uses precisely one of the off-\(P\) blocks in each term. The identity part of \(G\) contributes at most \(Ca\). Consequently
\[
 \frac{|p\,u^\dagger G v|}{T_b}
 \le C_b\left[
 \frac{|(Pu)^\dagger G(Pv)|+Ca}{F_{\tau P}}
 +\frac{1}{\sqrt{F_{\tau P}}}
       \sqrt{\frac{F_{A_+}}{F_{\tau P}}-1}
 \right],
\]
where the explicit deterministic \(C_b=c_b^{-r/2}(1+\tau)^{-r/2}\) may be multiplied by a constant in the second term. For low visibility at least one growing signed \(P\) channel, Kramers supplies the \(1/\sqrt{F_{\tau P}}\) factor for the represented \(P\) response after applying its physical row bound. An actual normalized top first moment of \(F_{A_+}/F_{\tau P}-1\) proves the same detector-event damping as the full-projector proof, but with a generally much smaller contact whose coefficients are the physical wavelet misses. For rank changes or vacuum zeros retain the same raw contact polynomial, using fixed-stratum continuity only where justified, or the earlier separate protected-mode cofactor identity. This does not estimate the positive contact first moment, solve the low wavelet remainder, or provide the missing actual \(T_b/Z_0\) comparison.
