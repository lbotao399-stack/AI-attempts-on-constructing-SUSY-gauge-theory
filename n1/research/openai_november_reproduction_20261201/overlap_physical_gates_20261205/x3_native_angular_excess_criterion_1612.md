# Microscopic compensation on regular angular tubes: a sharp normalized criterion

This gives a cutoff-independent criterion that improves a growing-compensation bound from bounded pressure to vanishing excess, when a genuine normalized native tube has a power-law transverse sublevel. It is a useful target for an actual native law, not an assertion that the physical ensemble obeys the criterion.

Take \(k=N\), \(m=1/N\), \(L=\log N\), with the exact physical \(D_m=D+m(I-D)\) on every field. For an index-zero chart suppose \(q\ge1\) real quaternion units (each a quartet of complex slots) constitute the designated low spectrum and the others form a hard sector. Use \(p_h\) for the positive hard-vacuum product, retaining the original Wilson, collar, and Haar factors. All sequences of assumptions are uniform at fixed \(q,d>0\):
1. On the chart define \(0\le r\le1\), with \(c r/N\le\sigma_\ell\le C r/N\) for all \(q\) soft units. At \(r=0\) interpret their mass dependence using the exact explicit polynomial limit, not by dividing by \(p_0\).
2. In the hard sector, \(\sigma\ge c_0/N\), with \(\#_h(\sigma\le s)\le C[1+(Ns)^4]\). No modeled replacement of hard modes is used.
3. Under the **normalized original hard-weighted chart law** \(\mu_h=d\mu_{\rm gauge}\,p_h/\int_{\rm chart} d\mu_{\rm gauge}\,p_h\), \(\mu_h(r\le t)\le C t^d\) for \(0<t\le1\). Neither an unweighted sublevel estimate nor absolute chart volume substitutes for this.

Then the original chart massless partition is positive, and
\[
 0\le \frac{Z_{G_N(1/N),\,{\rm chart}}}{Z_{0,\,{\rm chart}}}-1
 \le C (\log N)^{-(q+d/2)}.
\]
If also \(\mu_h(r\le t)\ge c t^d\) for all sufficiently small \(t>0\), the upper scale is sharp up to constants. For instance, four real transverse holonomy controls with \(q=2\) give the possible scale \(L^{-4}\). Applying this example to a particular angular family still requires proving items 1–3 in that family; even a verified flat angular family does not give an ambient law bound.

Proof. For every fixed \(a>0\), the exact compensated mode function satisfies
\[
 0\le I_k(x)=\log h_k(x)\le C_a(x/L)^a,\qquad k\gg_a1,\quad x>0 .
\]
Use \(e^{-v/x}\le C_a(x/v)^a\) in the integral for \(I_k\). For \(v\ge L/2\), integrate \(v^{-1-a}\) directly. For \(1\le v<L/2\), use \((1-e^{-v})^k\le e^{-\sqrt{k}}\); for \(0<v<1\) use \(v^k\), giving \(1/(k-a)\). These prove the bound without summing the uniform \(O(1/L)\) optical-profile error. The exact lower and upper estimate \(h_k(x)\asymp\max(1,x/L)\), including the exact zero coefficient \(c_k\asymp1/L\), is as in the growing-order companion. Dyadic hard counts and \(\rho^2\le\sigma^{-2}\) give \(\sum_h I_k(m^2\rho^2)\le C_a L^{-a}\sum_{j\ge0}2^{(4-2a)j}\le C_a L^{-a}\) for \(a>2\); choose \(a>q+d/2\) as well.

The physical soft vacuum factor is \(\prod_{\ell\le q}\sigma_\ell^2\) in the stated quartet convention, of order \(N^{-2q}r^{2q}\). On \(r\le L^{-1/2}\), the total compensated soft factor is bounded by \(C N^{-2q}(r^2+L^{-1})^q\); this remains true at exact zero by \(c_km^2\). Its restricted integrated excess is at most \(C N^{-2q} L^{-(q+d/2)}\). On the complement, \(x_\ell/L\le C/(Lr^2)\) and the product of soft enhancements minus one is bounded by \(C (Lr^2)^{-a}\) (the exponent in the small integral is uniformly bounded on this complement). Multiply by the vacuum weight, then dyadically sum in \(r\) from \(L^{-1/2}\) to \(1\) using \(\mu_h(r\le t)\le Ct^d\). The convergent dyadic sum gives the same \(N^{-2q} L^{-(q+d/2)}\). Hard enhancement contributes \(O(N^{-2q}L^{-a})\). The massless denominator is comparable to \(N^{-2q}\) in units of the chart hard partition, since \(r\) has at least fixed probability above a sufficiently small fixed \(r_*\). For a matching lower, take \(r\le c_*L^{-1/2}\) with fixed sufficiently small \(c_*\); then the compensated soft factor is bounded below by \(c N^{-2q}L^{-q}\) and \(p_0/p_h\) is less than half of it. The asserted lower sublevel then gives the matching scale. All integrals are nonnegative comparison weights on the actual chart.

This mechanism does not cover an exact vacuum-null component of positive normalized hard weight (\(d=0\)); there the direct \(L^{-q}\) soft contribution is retained but the denominator needs a separate nonsingular portion. It also does not control the true chart's ambient probability. No inference is made about the sign of the literal X3 source or a score gate.
