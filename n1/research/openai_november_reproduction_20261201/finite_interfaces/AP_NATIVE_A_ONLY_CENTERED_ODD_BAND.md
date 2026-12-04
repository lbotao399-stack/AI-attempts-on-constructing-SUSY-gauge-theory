# Three-offset native odd band test using only A

Use the same original balanced Hermitian odd mark A, physical signed AP vacuum, disjoint coherent sources, and actual positive folded spectral measure as AP_NATIVE_PARTNER_DYNAMIC_REFLECTION. Write
\[
A_k=\int \frac{2e^{-Ng/2}}{1+e^{-Ng}}\cosh[(N/2-k)g]\,dM(g)
\]
on integer clocks, where \(g\ge0\) is the lattice gap. On a finite real profile family this is a positive matrix measure; all statements below hold in Loewner order, or for a single profile. No first-step defect, equal-time norm, new odd source or alternate ensemble is used.

## Reflection centered moments without a half-clock insertion

For an integer stride \(d\ge1\), choose \(2d<\lfloor N/2\rfloor\) and ensure actual source supports are disjoint at all clocks used. Set \(n=\lfloor N/2\rfloor\). For even N put \(M_m=A_{n-md}\) for m=0,1,2. For odd N put \(M_m=(A_{n-md}+A_{n+1-md})/2\), without shifting any individual observable off integer clock; reflection makes the m=0 pair equal. Then exactly
\[
 M_m=\int T_m(q)\,d\nu(g),\qquad q=\cosh(dg),
\]
where \(T_0=1,T_1=q,T_2=2q^2-1\) and \(d\nu(g)=\cosh((N/2-n)g)/\cosh(Ng/2)\,dM(g)\). The odd-parity factor follows by averaging hyperbolic cosines at offsets \(md\pm 1/2\). The multiplier defining \(\nu\) is in [0,1]. Infinite-gap contact atoms make zero contribution at every disjoint clock, not a cancellation of undefined moments. Three even or five distinct odd native A clocks suffice.

Choose \(1<q_L<q_U\), define the exact contrast
\[
 Q=-\tfrac12 M_2+(q_L+q_U)M_1-(q_Lq_U+\tfrac12)M_0.
\]
The spectral polynomial is exactly \((q-q_L)(q_U-q)\). It is nonpositive outside the open band, including at static g=0, and bounded above by \((q_U-q_L)^2/4\) inside. Thus
\[
 M\big(\{q_L<\cosh(dg)<q_U\}\big)
 \succeq \nu\big(\{q_L<\cosh(dg)<q_U\}\big)
 \succeq \frac{4Q}{(q_U-q_L)^2}.
\]
A positive contrast is sufficient, not necessary. Even a real in-band contribution can be overwhelmed by a static or high-gap background. In one scalar direction with \(M_0>0\), the normalized contrast is exactly
\[
 Q/M_0=\frac{(q_U-q_L)^2}{4}
       -\operatorname{Var}_{\nu/M_0}(q)
       -(\mathbf E_{\nu/M_0}q-(q_L+q_U)/2)^2.
\]
Thus the test requires more than simply locating the mean gap. Failure does not establish absence of a band.

## Physical window and measurement

Take \(aN\to\mathcal T>0\), \(d/N\to\theta\in(0,1/4)\), and fixed rational \(q_L,q_U\). The physical energy band converges to
\([\operatorname{arcosh}(q_L)/(\theta\mathcal T),\operatorname{arcosh}(q_U)/(\theta\mathcal T)]\), strictly away from zero and infinity. The first clock remains bounded away from contact; the reads and coefficient scale require no explicit \(a^{-2}\) factor. There is no assertion that statistical errors are smaller on real data than for the partner contrast; the measured signed residual and coefficient-direction covariance determine that. Use the full original oriented raw source contrast first, with a separately verified positive native vacuum; if the vacuum-normalized lower confidence for Q is uniformly positive along an actual normalized physical history, this yields nonvanishing weight in a fixed positive energy band of that history. It does not prove constructibility, uniqueness, graded OS extension or a tuned path. Unlike the prior contact-first criterion, it does not charge escaping high energies through an unsmeared short-time deficit; at tied \(\theta\) the first read is macroscopic. A cofactor simulation must estimate the actual native integrated correlator, not replace it by a divided fixed-field data row.

An optional purpose-specific floor for survival relative to the midpoint is available by testing \(Q-\eta (q_U-q_L)^2 M_0/4\) as one linear contrast: if positive, at least fraction \(\eta\) of the midpoint-weighted mass lies in-band. That relative statement alone does not bound the absolute midpoint scale and cannot establish continuum odd survival.

Exact replay independently checks clock folding, both arcs, cap/negative outside, and a static-overwhelmed example; it contains no original gauge ensemble measurement.
