# Polynomial enclosure of the true absolute Ward covariance at a nonflat exterior

Fix the actual exterior \(E\), at any mass for which the original real undivided rows are available, including the light endpoint and Dirac zeros. Use the original conditional Wilson pair law \(W_E\), with Wilson exponent \(h\cdot x+k\cdot y+Jx^TOy\) and actual exterior staples and transport. All Pfaffian factors and marked-source contacts remain in the original row vector \(F_E\); a signed cofactor is never divided by the physical Pfaffian. Set \(Y_j=\lambda_j F_j\) with the unchanged absolute-mark weights, \(A=\|Y\|_1\), \(a=E_{W_E}A\), \(d\nu_E=A\,dW_E/a\), and \(R=Y/A\) where \(A>0\). The choice \(R=0\) on \(A=0\) is immaterial for \(\nu_E\). Signed normalized rows are exactly \(I/a\) for \(I=E_{W_E}Y\). A change of coordinate weights here is only for enclosures: divide back by \(\lambda_j\) before forming the original reader, or conjugate the reader accordingly.

## Positive polynomial lower and upper marks

Take any certified per-row polynomial envelope \(H_j\ge\sup|Y_j|\) on this fiber, with \(H_j=0\) terms removed. Such envelopes can use native homogeneous polynomial coefficient bounds; they are not asserted uniformly across exteriors. Put \(\tau_n=4^{-n}\binom{2n}{n}\), \(c_n=\tau_{n-1}-\tau_n>0\), and \(v=1-(y/H_j)^2\in[0,1]\). The two polynomials
\[
 U_{j,d}(y)=H_j(1-\sum_{n=1}^d c_nv^n),\quad
 L_{j,d}(y)=U_{j,d}(y)-H_j\tau_d v^{d+1}
\]
satisfy \(0\le L_{j,d}\le |y|\le U_{j,d}\le H_j\). Indeed, the square-root series is absolutely convergent also at \(v=1\) since the coefficients telescope and \(\tau_n\to0\). Its neglected tail lies in \([0,\tau_d v^{d+1}]\); nonnegativity of the lower polynomial follows from \(U_{j,d}\ge H_j\tau_d\). In particular no false exclusion of row zeros occurs. Their difference is exact, and its expectation can be materially smaller than the uniform \(H_j\tau_d\) for rows not near zero. Let \(l=\sum_jL_{j,d}(Y_j)\), \(u=\sum_jU_{j,d}(Y_j)\), \(M=\sum_jH_j>0\), so \(0\le l\le A\le u\le M\).

## Complete second moments without dividing at zero

For \(s\ge0\) use the finite geometric polynomial
\[
 g_s(u)=M^{-1}\sum_{j=0}^s(1-u/M)^j.
\]
Use \(YY^\top/A=0\) at \(A=0\), and define \(M_-=E_{W_E}[YY^\top g_s(u)]\), \(M_*=E_{W_E}[YY^\top/A]\). Pointwise the difference has rank at most one, is PSD, and its trace is at most
\[
 (u-l)+u(1-u/M)^{s+1}.
\]
To prove it off the zeros, use \(0\le g_s(u)\le1/u\le1/A\) and \(\sum_jY_j^2\le A^2\). The trace loss from changing \(A\) to \(u\) is at most \(A^2(1/A-1/u)\le u-A\); the loss from the geometric truncation is at most \(A^2(1-u/M)^{s+1}/u\le u(1-u/M)^{s+1}\). At a zero the matrix difference is zero. Set \(e=E_{W_E}[(u-l)+u(1-u/M)^{s+1}]\). Thus \(0\preceq M_*-M_-\preceq eI_d\), with a dimension-free trace bound \(e\) as well. The last moment can also be bounded by \(M/(s+2)\) by scalar maximization, though its measured conditional polynomial expectation may be much sharper. Both terms are nonnegative even under cancellations.

With \(a_-=E_{W_E}l>0\), \(a_+=E_{W_E}u\), the **centered** original covariance satisfies
\[
 {M_-\over a_+}-{II^\top\over a_-^2}\ \preceq\
 \operatorname{Cov}_{\nu_E}R\ \preceq\
 {M_-+eI_d\over a_-}-{II^\top\over a_+^2}.
\]
This retains all off-diagonal signed terms; the two squares from the normalization may not be dropped. If the certified \(a_-\) is zero, there is no claimed normalized bound on that fiber (the unnormalized bounds remain valid). For a fixed target vector it is possible to use just the contracted nonnegative matrix moment rather than the full matrix. A legitimate stricter directional bound needs actual signal lower evidence, not the small interval width of a row that may cancel.

## Outer disintegration and scope

If \(W^{\rm out}\) is the actual pure Wilson exterior marginal, the original exterior law is \(a(E)dW^{\rm out}/E_{W^{\rm out}}a(E)\), not \(W^{\rm out}\) itself. Its upper-envelope proxy is \(a_+(E)dW^{\rm out}/E a_+\). The proxy is the convex combination of the original law and the normalized nonnegative residual measure \((a_+-a)dW^{\rm out}\), so its total variation from the original is at most \(E(a_+-a_-)/E a_+\); this remains conditional on certifying those exterior expectations. The coupling is on the same exterior, not independent mass histories. It does not make repeated inner samples independent exteriors. The exact arbitrary-staple invariant recurrence can now evaluate \(I,a_\pm,M_-,e\) from a finite set of native real polynomial moments with its rigorous Taylor tails and actual tilted partition; a frame rotation transports every row polynomial, not just Wilson staples. The resulting polynomial degree grows with both truncations, so a good envelope and tight small-mark moments matter for practicality. No light-mass spectral, actual exterior integrated sign, or score jump follows from this algebra alone.

The independent verifier passed 2,094 exact rational assertions over 192 mixed-sign, tilted discrete test fibers, including zeros, PSD comparisons, centered covariance enclosures, and the exterior total variation inequality. These are algebraic checks, not a native light-mass numerical integration.
