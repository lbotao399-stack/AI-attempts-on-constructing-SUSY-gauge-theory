# Outer absolute-law covariance by exact conditional replicas

Keep the true pure-Wilson outer marginal \(W^{\rm out}\), and write \(W_E\) for its actual complete conditional Wilson fiber (e.g. original marks plus the coupled clock-4–5–6 block). On that fiber let \(Y=\operatorname{diag}(\lambda)F\) retain all raw undivided native Pfaffian and contact rows, \(A=\|Y\|_1\), \(a(E)=E_{W_E}A\), \(I(E)=E_{W_E}Y\). Put \(Z_A=E_{W^{\rm out}}a\), \(I_\ast=E_{W^{\rm out}}I\). The actual outer law is \(a(E)W^{\rm out}/Z_A\). Its between-exterior covariance for the normalized signed row is exactly
\[
\Gamma={E_{W^{\rm out}}[I(E)I(E)^T/a(E)]\over Z_A}-
{I_\ast I_\ast^T\over Z_A^2}.
\]
Use \(I I^T/a=0\) at \(a=0\), valid because \(\|I\|_1\le a\). This is the distinct missing shared-exterior term when inner histories are conditionally independent given the same exterior. It is not the one-history \(E[YY^T/A]\) and not \(I_\ast I_\ast^T/Z_A\).

## Replicate outer moments, not the original reader

Let known local polynomial envelopes satisfy \(0\le L(X)\le A(X)\le U(X)\le K(E)\) on each fiber \(E\), in its original Wilson measure. A finite certified \(K(E)>0\) may depend on \(E\); the identities hold conditional on \(E\). Use existing pointwise square-root envelopes and put \(l(E)=E_{W_E}L,\ u(E)=E_{W_E}U\). Let \(X_0,X_1,\ldots\) be conditionally independent *complete* fibers drawn from \(W_E\), keeping the same exterior. The symmetric matrix observable
\[
B_j(E)=\frac{Y(X_0)Y(X_1)^T+Y(X_1)Y(X_0)^T}{2K(E)}
   \prod_{r=2}^{j+1}\left(1-\frac{U(X_r)}{K(E)}\right)
\]
has conditional mean \( I I^T K(E)^{-1}(1-u(E)/K(E))^j\). Its sample need not be PSD. The additional replicas are independent **whole fibers** as required by the conditional product; the links inside a fiber retain their true coupled Wilson law. The same replica can be reused across nested prefixes of \(j\). For a fixed directional covariance replace the symmetrized product by the two scalar projections. No division by \(a(E)\), by a local row, or by the physical Pfaffian is performed. Let \(B_{\le s}=\sum_{j=0}^s B_j\) and \(M_s=E_{W^{\rm out}}E_{W_E^{\otimes(s+2)}}B_{\le s}\).

The residual differs from the desired outer matrix by a PSD matrix with dimension-free trace at most
\[
\mathcal E_s=
E_{W^{\rm out}}\left[u-l+u(1-u/K)^{s+1}\right].
\]
Indeed \(I I^T\) is rank one and \(\|I\|_2^2\le a^2\). For \(a>0\) changing \(1/a\) to \(1/u\) costs at most \(a^2(1/a-1/u)\le u-a\) in trace. The truncated geometric series costs at most \(u(1-u/K)^{s+1}\) by the same estimate. At \(a=0\) the exact and truncated matrices vanish. The error expression itself has a nonnegative replica formula: \(u-l=E[U-L]\), and \(u(1-u/K)^{s+1}=E[U(X_0)\prod_{r=1}^{s+1}(1-U(X_r)/K)]\). Thus it can be estimated by the same fiber moment engine and original exterior; no cutoffs on \(a(E)\) or good-exterior exclusions are necessary. There is additionally the unconditional bound \(\mathcal E_s\le E[U-L]+E[K]/(s+2)\), since \(x(1-x)^{s+1}\le1/(s+2)\) on \([0,1]\); a sharp use requires the measured genuine residual expectation, not this coarse bound.

If \(Z_-=E_{W^{\rm out}}l>0\), \(Z_+=E_{W^{\rm out}}u\), then the centered covariance obeys
\[
{M_s\over Z_+}-{I_\ast I_\ast^T\over Z_-^2}\preceq \Gamma
\preceq {M_s+\mathcal E_s\mathbf1\over Z_-}-{I_\ast I_\ast^T\over Z_+^2}.
\]
Here \(M_s\) is positive as an expectation even though individual products are signed. If the target is \(\operatorname{tr}(B\Gamma)\) for a symmetric reader rather than a matrix, enclosing the residual trace directly costs at most \(\|B\|_{\rm op}\mathcal E_s/Z_-\), not a bound proportional to the row count. Use original row weights (or conjugate \(B\) back).

These exact formulas turn the hard exterior covariance into a family of original-exterior expectations of products of one-fiber polynomial moments. The existing exact leaf and middle-cubature formulas apply to each individual fiber, at its actual finite degree. This does not replace a proof of outer mixing or an exterior integration: \(Z_-\), residual expectations, and a useful bound at the native reader scale must still be certified. No B08 gate or score credit.

## Quadratically faster certified alternative to the geometric inverse

For outer fibers where the geometric cap \(E[K]/(s+2)\) is unhelpful, the inverse can be accelerated without losing the PSD direction. For \(n\ge1,\ 0\le u\le K\), define
\[
r_n(u)=\left(\frac{\mathsf U_n(1-u/K)}{n+1}\right)^2,\qquad
g_n(u)=\frac{1-r_n(u)}{u},
\]
where \(\mathsf U_n\) is the Chebyshev polynomial of the second kind. The quotient extends as a polynomial of degree at most \(2n-1\) because \(r_n(0)=1\). If \(x=\cos\theta=1-u/K\), then \(|\mathsf U_n(x)|\le n+1\) by summing the unit-modulus terms in \(\sin((n+1)\theta)/\sin\theta\). Thus \(0\le r_n\le1\), \(0\le g_n(u)\le 1/u\). The same formula also gives, without a lower assumption on \(u/K\),
\[
u r_n(u) \le \frac{u}{(n+1)^2(1-(1-u/K)^2)}
=\frac{K}{(n+1)^2(2-u/K)}
\le\frac{K}{(n+1)^2}.
\]
The endpoint \(u=0\) has zero residual of this weighted type. Substituting \(M_n=E[I I^T g_n(u)]\) retains the same centered PSD bracket with \(\mathcal E_n=E[u-l+u r_n(u)]\le E[u-l]+E[K]/(n+1)^2\). Error is genuinely quadratic in the available polynomial degree, compared with the preceding linear uniform cap. This concerns deterministic enclosure width, not Monte Carlo variance.

Each power of \(u/K\) is the conditional mean of a product of that many independent complete \(U(X_i)/K\); use the same two signed-row replicas as above for \(I I^T\). Exact deterministic averaging avoids introducing alternating sample noise. A targeted test can compute the real scalar \(u(E)\) once via the certified polynomial fiber moment engine and evaluate \(g_n\) by recurrence; it need not expand a high-power mixed exterior polynomial. The measured residual \(u r_n(u)\) can also be smaller than the universal cap, and remains nonnegative. The new approximation cannot compensate a loose absolute-mark envelope \(u-l\) or an uncontrolled global \(E[K]/Z_-\).

## Sharp minimax weighted inverse over all polynomials of the same degree

The optimal uniform residual at a fixed polynomial budget is explicit. For integer \(d\ge2\), set
\[
p_d(u)={K\over 2d^2}\left[1-\mathsf T_d(1-2u/K)\right],\qquad
r_d(u)=p_d(u)/u,\qquad g_d(u)=(1-r_d(u))/u
\]
with both continuous extensions at zero. Since \(p_d(0)=0,\ p_d'(0)=1\), \(g_d\) is a polynomial of degree at most \(d-2\). The derivative bound \(|\mathsf T'_d(x)|\le d^2\) on \([-1,1]\) follows from \(\mathsf T'_d=d\mathsf U_{d-1}\). Hence \(0\le p_d(u)\le u\) and \(g_d\) preserves the PSD enclosure. The exact trace-residual cap is \(K/d^2\) because \(\mathsf T_d\in[-1,1]\) and reaches \(-1\). It is optimal in this deterministic polynomial class: for any competing inverse \(g\) of degree at most \(d-2\) preserving \(0\le g\le1/u\), \(p(u)=u(1-u g(u))\) is a degree-\(\le d\) polynomial with \(p'(0)=1\) and \(0\le p\le M=\|p\|_\infty\). Subtract \(M/2\) and apply the Markov polynomial inequality scaled to \([0,K]\) to get \(1\le d^2 M/K\). Thus no other polynomial inverse of the prescribed degree attains a smaller worst-case weighted residual. At degree \(2n-1\), \(d=2n+1\) improves the preceding second-kind cap from \(K/(n+1)^2\) to \(K/(2n+1)^2\). These are uniform bounds before averaging; a geometry-informed measured residual can still be smaller. 

## Positive absolute-mark envelopes at linear inverse degree

The \(|Y_j|\) envelope error can itself be reduced from the binomial square-root uniform \(O(d^{-1/2})\) to a constructive \(O(d^{-1})\), while keeping both envelopes polynomial and in \([0,H_j]\). For integer \(m\ge2\) put
\[
\Phi_m(t)=\left(\frac{\mathsf U_{m-1}(\sqrt{1-t^2})}{m}\right)^4,\quad
Z_m=\int_0^1\Phi_m(t)\,dt,\quad L_m(x)=\frac{x}{Z_m}\int_0^x\Phi_m(t)\,dt .
\]
The fourth power removes the square root by polynomial parity. Thus \(\Phi_m\) is an even polynomial of degree at most \(4m-4\), and \(L_m\) is an even polynomial of degree at most \(4m-2\). For \(x\in[0,1]\), \(0\le L_m(x)\le x\). Put \(\epsilon_m=\min(1,16/(3m))\), \(U_m(x)=L_m(x)+\epsilon_m(1-L_m(x))\). Then \(L_m(x)\le|x|\le U_m(x)\le1\) for \(|x|\le1\).

For the stated constant, with \(t=\sin\alpha\) the positive kernel is \(\Phi_m(t)=[\sin(m\alpha)/(m\sin\alpha)]^4\le\min(1,(mt)^{-4})\). On \(0\le t\le 1/(2m)\), \(\alpha\le(2/\sqrt3)t\), so \(m\alpha\le1/\sqrt3\); the sine Taylor lower bound and \(\alpha\ge t\) give \(\Phi_m(t)\ge(17/18)^4>3/4\). Hence \(Z_m\ge3/(8m)\). Splitting at \(1/m\) gives \(\int_0^1 t\Phi_m(t)dt\le1/m^2\), so \(x-L_m(x)\le8/(3m)\). For \(x\le1/2\) divide by \(1-L_m(x)\ge1/2\). For \(1/2\le x<1\) use \(x-L_m(x)\le x(1-x)(mx)^{-4}/Z_m\), yielding relative error \(\le64/(3m^3)\le16/(3m)\) after dividing by \(1-L_m(x)\ge1-x\). The endpoint \(x=1\) is exact; \(x<0\) follows by evenness. Scaling by \(H_j\) and substituting \(x=Y_j/H_j\) gives strictly nonnegative envelopes with both upper and lower in \([0,H_j]\). Their measured gap is exactly \(H_j\epsilon_m(1-L_m)\), and \(K=\sum_jH_j\) is unchanged. Coefficients are rational when \(H_j\) is rational; the remaining actual fiber contractions at the larger polynomial degree are required.

## Cancellation-free evaluation of the sharp inverse

For deterministic evaluation near \(u=0\), the quotient formulas for \(g_d\) are avoidable. Put \(\alpha=\arcsin\sqrt{u/K}\). The sharp residual is the normalized Fejér kernel
\[
r_d(u)=\left(\frac{\sin(d\alpha)}{d\sin\alpha}\right)^2
=\frac{d+2\sum_{k=1}^{d-1}(d-k)\cos(2k\alpha)}{d^2}.
\]
Subtract the corresponding identity at zero, use \(1-\cos(2k\alpha)=2\sin^2(k\alpha)\), and divide by \(u\). This gives the exact finite **sum of squares**
\[
g_d(u)=\frac{4}{Kd^2}\sum_{k=1}^{d-1}(d-k)\mathsf U_{k-1}(\sqrt{1-u/K})^2 .
\]
Each squared factor is itself a polynomial in \(u/K\); its maximum polynomial degree is \(d-2\). This representation certifies positivity and avoids subtracting nearly identical numbers or dividing by \(u\); \(g_d(0)=(d^2-1)/(3K)\). It is useful when the absolute local mark almost vanishes. For intervals it bounds each low-order tight scalar recurrence without a global cancellation.

For a directed numerical evaluation of \(L_m\), one need not expand the oscillatory \(\Phi_m\) coefficients: Gauss-Legendre with \(2m-1\) positive nodes integrates the degree-\(\le4m-4\) kernel exactly on each of \([0,1]\) and \([0,|x|]\). Evaluate the nonnegative fourth-power recurrence at certified nodes and use the analytic lower bound for \(Z_m\). Thus both the \(|Y_j|\) and reciprocal approximations have implementations without signed monomial cancellation near zeros, even though their moment-engine representations are exact polynomials.
