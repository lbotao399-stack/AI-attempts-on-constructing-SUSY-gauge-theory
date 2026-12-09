# D05 integrated detector error without a fifth-gap event

Keep the original AP adjoint overlap gauge integral at \(\beta=3\log N/\pi^2\), \(V=N^4\), physical \(x=3/(8N^2)\), and genuine separated opposite-Weyl calibration \(c_1\). Let \(C\) be the actual minimal positive-index-four sector. Let \(p_{\mathrm{red}}\) be its original deleted-exact-quartet coefficient, and \(W\ge0\) the bounded fixed separated matrix profile from the original numerator. Put
\[
 A_W=\int_C p_{\mathrm{red}}W\,d\mu_\beta,\qquad
 P_x=\frac{1}{x c_1}\int_C G_P(x)\,d\mu_\beta .
\]
Use an auxiliary floor \(0<y\le x/2\) for the proof detector, not for the original physical calibration. Apply the matrix-profile lower certificate with \(S_y=(yM_y^{-1})^k\) at any fixed integer \(k\ge1\), and let it be \(B_{y,k}\). Use the positive cofactor secant \(L_{\rho,y}\), with fixed \(0<\rho<1\). Higher-nullity sectors contribute zero to the detector. Then
\[
 0\le \frac{A_W-\int_C L_{\rho,y}B_{y,k}\,d\mu_\beta}{c_1}
 \ \le C_{\rho,k} P_x\left[\frac{y}{x}+
                     V\left(\frac{y}{x}\right)^k\right].
\]

## Omitted-spectator sum at the physical floor

On \(C\), write \(s_j\) for the positive squared singular values, one per native quartet (ignore unit factors). Then \(G_P(x)=x\prod_j g_P(s_j,x)\) and \(p_{\mathrm{red}}=\prod_j s_j\). For \(s_j\le x\), the exact positive excess satisfies \(g_P(s_j,x)-s_j\ge c x\), uniformly for \(x\le1/2\). Indeed \(z=s_j/[x(1-s_j)]\le2\), and the continuous positive function \(z(e^{\ell(z)}-1)\) tends to 1 at zero. Multiply by \(1-s_j\ge1/2\). Retaining the singleton terms in the positive excess expansion gives the deterministic estimate
\[
 x^2 p_{\mathrm{red}}\sum_{s_j\le x}s_j^{-1}\le C G_P(x).
\]
This sums the true spectator inverse-squared cost before gauge integration, even on histories with many ultrasoft quartets. No union bound over the number of soft modes is used.

## Error at the detector floor

With the matrix certificate, \(0\le B_{y,k}\le W\) and \(W-B_{y,k}\le C\min(1,b)\), \(b=\operatorname{Tr}_{\mathbb H}(S_y-P_0)\). For \(b\le1\) this follows from the trace-quadratic formula and its contamination correction; for \(b>1\) use boundedness of \(W\). Nonzero mode contribution to \(b\) is at most \(C_k\min(1,(y/s_j)^k)\) per quartet, using the exact \(M_y=yI+(1-y)M\). Unit modes give at most \(CV y^k\).

Similarly \(0\le L_{\rho,y}\le p_{\mathrm{red}}\) and its fractional deficit is bounded by \(C_\rho\min(1,\sum_j\ell(s_j/[y(1-s_j)]))\): use \(G_P(y)/y=p_{\mathrm{red}}\exp(\sum\ell)\) and the positive excess contraction for the secant, followed by the trivial bound 1. For the calibrated dilation law the large-argument decay of \(\ell\) gives \(\min(1,\ell(s_j/[y(1-s_j)]))\le C_k\min(1,(y/s_j)^k)\). The inequality \(\min(1,\sum a_j)\le\sum\min(1,a_j)\) holds for nonnegative \(a_j\). The product deficit is therefore bounded by \(C p_{\mathrm{red}}\) times the sum of these scalar losses. For \(s_j\le x\) each loss is \(\le C y/s_j\), paid by the physical-floor singleton expansion. For \(s_j>x\) bound each loss by \(C_k(y/x)^k\), with only \(O(V)\) hard slots and \(x p_{\mathrm{red}}\le G_P(x)\). Integration proves the estimate.

With the available bulk bound \(P_x\le C\exp(C K_N)\), \(K_N=V\beta^{-p}\), \(0<p<1/20\), this gives exponential calibrated accuracy at \(y=x\exp(-L K_N)\) for sufficiently large \(L\), without an auxiliary event or an external fifth gap. The formula is sharper if genuine charged \(P_x\) improves, since it separates the linear soft cost from the \(k\)-th order hard error. It proves coverage of the exact calibrated coefficient, not a positive lower bound for that coefficient or a new score.
