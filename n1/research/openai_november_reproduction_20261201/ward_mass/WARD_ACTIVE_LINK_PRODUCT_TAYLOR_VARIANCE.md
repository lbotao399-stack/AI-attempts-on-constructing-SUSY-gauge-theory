# Variance-sensitive conditional Wilson sign certificates

Freeze an exterior and keep the complete original real signed Ward/cofactor mark \(F\) on the active links. Let \(W\ge0\) be a common positive Wilson Taylor weight and write \(Z=\int W\), \(N_1=\int FW\), \(Q=\int F^2 W\) with active Haar. Write \(r=W_{\rm Wilson}/W\) after removing the common positive constant. The exact conditional mean differs from \(N_1/Z\) by at most
\[
\sqrt{Q/Z-(N_1/Z)^2}\sqrt{\chi^2},\qquad
\chi^2=\mathbb E_W[(r/\mathbb E_W r-1)^2].
\]
For relative Taylor shortfall at most \(\epsilon<1\), \(r\in[1,(1-\epsilon)^{-1}]\). If \(r\in[a,b]\) the bound \(\chi^2\le(b-a)^2/(4ab)\) follows by averaging \((r-a)(r-b)\le0\) and optimizing over \(\mathbb E_W r\). In particular \(\chi^2\le\epsilon^2/[4(1-\epsilon)]\). A strict negative conditional mark with margin \(\delta\) follows from \(N_1+\delta Z<0\) and \((N_1+\delta Z)^2>\chi^2_{\rm upper}(QZ-N_1^2)\).

On disjoint-interaction active pivots (no incident plaquette contains two active links), each local shifted positive Taylor weight is a product over pivots after the exterior is fixed. The base law factors even though \(F\) does not. Set the relative shortfall of the *group* of incident factors at pivot \(i\) to \(\epsilon_i\); the normalized likelihood factors as well. The sharper exact tensorization and bound are
\[
1+\chi^2=\prod_i(1+\chi_i^2)
 \le\prod_i\left(1+\frac{\epsilon_i^2}{4(1-\epsilon_i)}\right).
\]
For \(k\) pivots and \(\epsilon_i\le\epsilon/\sqrt{k}\), \(0<\epsilon\le1/2\), this is at most \(e^{\epsilon^2/2}\); worse shortfalls can be allocated by their squared budget rather than a sum. Construct each group's shortfall by choosing the incident factors' degrees using their bounded Wilson arguments. This separation applies to the reference and weight error only; \(N_1,Q\) still contract the complete signed source over all active links with one shared exterior and every contact. The moment test may be repeated on different exteriors without requiring the same sign everywhere.

In exterior averaging use the true positive phase-space weight. If on a good region the exact conditional mean is at most \(-\delta\) times its conditional absolute mark, the total mean stays negative when the bad region supplies strictly less than \(\delta/(1+\delta)\) of the total absolute mark. Ordinary bad-event probability does not establish that weighted condition. A product reference including a coupled Pfaffian would need its own likelihood test; here the signed Pfaffian remains in \(F\). A separate signed partition check is still required where the result is normalized.

Verification: 1,512 independent BigInt assertions checked factorization and the bound on product two-point distributions. No physical contracting value or marked exterior estimate is supplied.
