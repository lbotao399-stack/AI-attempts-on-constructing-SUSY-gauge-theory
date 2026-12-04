# Native midpoint escaped mass from A-only separated clock reads

Use the scalar original bounded balanced Hermitian mark A and normalized physical AP thermal measure of AP_NATIVE_MIDPOINT_PARTNER_BOUNDARY. On an integer temporal circumference T=Ma, put q=exp(-ag), \(m_i=C_A(ia)=\int(q^i+q^{M-i})\,d\mu_a\). These are the original positive-sign, time-reflected A reads at separated clocks, with the same thermal normalization. Let \(H\) be a uniform upper bound on \(\mu_a([0,\infty))\), e.g. \(\|A\|^2\). Define \(w(q)=4q/(1+q)^2\); the native midpoint reflected \(2B/a\) boundary defect is governed by escaped \(w\,d\mu_a\), not by unweighted high-frequency mass. All comparisons below keep both thermal arcs.

## Two-clock certificate

For \(1<j<M-1\), \(D_j=m_1-m_j\) is nonnegative exactly:
\[
D_j=\int q(1-q^{j-1})(1-q^{M-j-1})\,d\mu_a .
\]
If \(V_a(G)=\int_{g\ge G}w\,d\mu_a\), set \(J_a(G)=(1-e^{-(j-1)aG})(1-e^{-(M-j-1)aG})\). The bounds \(q\le w\le4q\) imply
\[
\max\{0,D_j-H(j-1)aG\}\le V_a(G)\le \min\{H,4D_j/J_a(G)\}.
\]
For numerical interval input replace \(D_j\) by the lower or upper endpoint as appropriate. The first inequality splits low and high gaps and bounds \(1-q^{j-1}\le(j-1)aG\) at low gaps, while the second restricts the nonnegative integrand to high gaps. Thus at fixed T bounded below, filtered tightness along any sequence \(a\to0\) is equivalent to
\[
\lim_{t\downarrow0}\limsup_{a\downarrow0}\big[C_A(a)-C_A(a\lfloor t/a\rfloor)\big]=0.
\]
For necessity first take G large by tightness and then t small; for sufficiency fix t, send G to infinity in the upper bound, then send t to zero. Use \(t<T/4\). The iterated order matters.

## Refined clock compiler recovering the signed contrast without factor four

Define the polynomial
\[
P_L(q)=q\sum_{k=0}^L(k+1)((1-q)/2)^k=\sum_{i=1}^{L+1}c_i q^i.
\]
It obeys \(0\le w-P_L\le d_L w\) on [0,1], where \(d_L=(L+3)2^{-L-2}\). Indeed the relative series tail with \(x=(1-q)/2\) is \(x^{L+1}[(L+2)-(L+1)x]\), increasing in \(x\in[0,1/2]\). At q=0 the original absolute inequality follows directly. By binomial expansion \(\sum_i|c_i|\le B_L=(L+1)(L+2)/2\).

For integers \(\ell\ge1,\ 2(L+1)+\ell<M\), use the same original A reads
\[
S_{a,\ell,L}=\sum_{i=1}^{L+1} c_i [m_i-m_{i+\ell}],
\qquad
V_a^{\rm sm}(\delta)=\int w(q)(1-e^{-\delta g})\,d\mu_a,\quad \delta=\ell a.
\]
The reversed thermal arcs give exactly
\[
S_{a,\ell,L}=\int (1-q^\ell)\left[P_L(q)-\sum_i c_i q^{M-i-\ell}\right]d\mu_a .
\]
Thus if \(|S-S_{\rm read}|\le E\), with \(E=\sum_i |c_i|(e_i+e_{i+\ell})\) for separate intervals of radii \(e_i\), then
\[
\max\{0,S_{\rm read}-E-R\}\le V_a^{\rm sm}(\delta)
\le \min\{H,(S_{\rm read}+E+R)/(1-d_L)\},
\qquad R=HB_L\ell/(M-L-\ell).
\]
The wrap error follows from \(1-q^\ell\le\ell(1-q)\) and \((1-q)q^r\le1/(1+r)\), where \(r\ge M-L-1-\ell\); the estimate also allows exact signed wrap arithmetic, if known. A shared covariance or same-path joint confidence can bound E in the actual linear direction; independent-clock errors are not required. Equivalently the sharp linear estimate differs from the target by at most \(Hd_L+R+E\). No equal-time read is used, the noise envelope grows only quadratically in polynomial order, and R can be made small for small \(\delta/T\).

On any subsequence with \(\mu_a\to\mu\) vaguely on \([0,\infty)\), \(\tau_a=\int w\,d\mu_a\to\tau\), and T bounded below, fix \(\delta>0\) and set \(\ell=\lfloor\delta/a\rfloor\). Then
\[
\lim_a V_a^{\rm sm}(\ell a)=\tau-\int e^{-\delta g}d\mu(g).
\]
The subtracted test is uniformly approximable by compact cutoffs and converges uniformly on each compact gap interval; the total masses are bounded. Sending \(\delta\) to zero gives the exact escaped midpoint mass \(\kappa=\tau-\mu([0,\infty))\). The same ordered extrapolation works using only \(S_{a,\ell,L}\), with rigorous error envelope tending to zero by taking L to infinity as \(\delta\downarrow0\) slowly enough that \(B_L\delta\to0\), and extrapolating in a at each fixed L and \(\delta\). If the estimated S has no limit, its liminf/limsup obey the same envelopes. An arbitrary diagonal trajectory is not certified: for example a single escaping gap \(g=a^{-1/2}\) has \(\kappa>0\) for nonvanishing atom weight, whereas \(\delta=a^{3/4}\) makes \(V_a^{\rm sm}(\delta)\to0\).

This gives an A-only observable and error envelope for the native reflected partner boundary, not a substitute for constructing or measuring the critical ensemble. Physical \(D_j\) and S are not evaluated here. It does not address multipoint collisions or Ward contacts.

The accompanying replay passes 15,300 exact rational point-gap and polynomial bounds; this is an algebraic certificate, not a native measurement.
