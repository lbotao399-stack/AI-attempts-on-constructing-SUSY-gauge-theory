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
