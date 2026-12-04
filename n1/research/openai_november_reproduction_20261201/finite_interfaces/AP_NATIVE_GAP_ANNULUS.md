# A two-shift ungraded AP gap annulus, not a zero-gap band

Use the original positive, Gauss-projected transfer \(T\), one complete Hermitian odd source \(O\), and one even integer power \(k\ge2\). This extends AP_NATIVE_UNGRADED_HARMONIC_BAND.md by proving a **lower as well as upper** relative spectral gap for a portion of the native source, using an extra ordinary AP separation. Exactly matched or static pairs are not included. All powers refer to unmarked arcs if \(O\) occupies fixed complete strips. The coincident one-sided input below is the true operator product with its physical contacts, not a product of lattice Grassmann coordinatizations.

With \(Z_k=\operatorname{Tr}T^k,\ \rho=T^k/Z_k\), use
\[
 U=\operatorname{Tr}(\rho O^2),\quad
 B=\operatorname{Tr}(\rho O\rho O),\quad
 B_{1/2}=\operatorname{Tr}(\rho^{1/2}O\rho^{3/2}O).
\]
Thus \(B_{1/2}\) uses the same unmarked total power \(2k\) as \(B\), at arcs \(k/2,3k/2\). The same \(Z_k^2\) normalizes both, regardless of the ordinary physical period needed by the insertion strips. No grading or periodic spin structure is used. For each unordered odd pair with normalized weights \(x,y\) at power \(k\), put
\[
  u=\frac{2\sqrt{xy}}{x+y}
      =\operatorname{sech}(k|\omega|/2),\qquad
  h=\frac{2xy}{x+y}\le \tfrac12 u^2,\qquad
  \omega=\log(\lambda_i/\lambda_j).
\]
Its contribution to \(U\) is \(U_{\mathrm{pair}}=(x+y)|O_{ij}|^2\). The two \(B\) ratios on this pair are \(h\) and \(h/u\), respectively. Terms with \(xy=0\) give zero to both readings.

Fix \(0<l<r<1\) for the target \(l\le u\le r\), i.e.
\[
   \frac{2}{k}\operatorname{arcosh}(r^{-1})\le|\omega|
       \le\frac{2}{k}\operatorname{arcosh}(l^{-1}).
\]
Set \(\lambda=1/(l+r)\), \(d=lr/[2(l+r)]\), \(M=1/l-\lambda>0\), and \(W=B_{1/2}-\lambda B-dU\). For the signed pair ratio \(z=h(1/u-\lambda)\), one has \(z\le d\) on the **whole complement** of the target. If \(1/u-\lambda\le0\) this is immediate; otherwise,
\[
 z\le (u-\lambda u^2)/2,\qquad
 (u-\lambda u^2)/2-d=-\lambda(u-l)(u-r)/2 .
\]
Hence \(W>0\) certifies actual source weight in a finite nonzero-gap annulus. The single-pair envelope is sharp: the maximal pair uses \(x+y=1\) and inverse gap giving \(u=(l+r)/2\), with margin \((r-l)^2/[8(l+r)]\); the endpoint thresholds are attainable in that same two-level comparison. This avoids the false implication that a low band alone controls a centered Ward insertion, which kills the exact \(\omega=0\) sector.

For the original target \(\operatorname{Tr}(T^k O T^{2k} O)/Z_{\rm AP}\) on that same lattice, let \(Q=Z_{\rm AP}/Z_k^3\), with the original physical circumference. The actual annulus part obeys
\[
 C_{\rm ann}\ \ge\ \frac{4d}{M^2Q}\,(B_{1/2}-\lambda B-dU)_+.
\]
Indeed the raw AP pair factor relative to \(U_{\rm pair}\) is \(h(x+y)/2\ge h^2\). In the annulus, \(z\le Mh\), so \(h^2\ge 4d(z-d)/M^2\) whenever \(z>d\), using \((z-2d)^2\ge0\). Outside the annulus the right-hand side is nonpositive. For actual unequal target arcs \(a,b\ge k\), put \(p=(a+b)/k-1\) and \(Q=Z_{\rm AP}/Z_k^{(a+b)/k}\). The original AP pair factor is at least \(h^p\) by the geometric-mean argument of the previous packet. The same proof gives multiplier \(M^{-p}p^p d^{p-1}/(p-1)^{p-1}\) for \(p>1\) in place of \(4d/M^2\), and \(M^{-1}\) for \(p=1\), by scalar minimization on \(z>d\). Choose even \(k\) not greater than the actual shorter unmarked arc for an odd original cutoff or a two-step mark. Multiplication by \(\sinh[2\operatorname{arcosh}(1/r)/k]\) supplies a lower bound for the **positive annulus spin-summed gap-weighted** mark from these same data; it does not set the sign of an E/B cancellation in the full signed Ward row.


## Same-circumference contact-free option on an even unmarked target

If the true unmarked total power \(K=a+b\) is even, there is another annulus certificate preserving **both the target circumference and its original signed vacuum** without the coincident mark. With integer \(q\ge1\) and \(2q<K/2\), read three complete, strictly separated, original AP values \(G_j\) with unmarked arcs \(K/2\pm jq\), \(j=0,1,2\), and unchanged physical \(Z_{\rm AP}\). On the positive exactly centered spectral measure \(\mu\) in the directed pair convention, \(G_j=\int\cosh(jq\omega)\,d\mu\). Put \(x=\cosh(q\omega)-1\), which is monotonic in \(|\omega|\). Then the three ordinary readings give actual moments
\[
 M_0=G_0,\qquad M_1=G_1-G_0,\qquad M_2=(G_2-4G_1+3G_0)/2 .
\]
For \(0<A<B\), the signed polynomial \((x-A)(B-x)\) is nonpositive outside the gap annulus and at most \((B-A)^2/4\) inside. Thus with \(\mathcal W=-M_2+(A+B)M_1-ABM_0\), the exactly centered annulus mass is at least \(4(\mathcal W)_+/(B-A)^2\). At the physical generally uncentered arcs \(a,b\) the pair weight increases by \(\cosh[(a-b)\omega/2]\), giving at least that same lower bound. Keeping full strips means the no-contact condition is on the **bare unmarked** arcs, not merely the nominal source center separation. Choose rational \(A,B\) for exact outward combination; if the measured \(\mathcal W\) is not positive the test is inconclusive. Neither signed cross-response pairs nor a fixed gauge exterior can replace this positive original spectral measure.

The adjacent checker used 36,000 rational comparisons with 439 strict witnesses for the first route and 12,000 rational comparisons with 458 strict witnesses for the three-shift alternative. No native trace positivity margin has yet been measured, and neither certificate gives an E/B cancellation or a score.

