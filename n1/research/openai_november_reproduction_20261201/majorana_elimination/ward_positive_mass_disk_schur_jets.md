# Sharp jet sign screen inside the original positive-reference mass disk

Assume the uniform **original two-history** unnormalized determinant \(F(z)\) is holomorphic on \(|z|<b\), real on the real axis and certified \(|F(z)|\le M\) throughout, in the same positive-reference units at all masses. For light endpoints \(\pm d\) with \(0<d<b\), write \(s=d/b,\ f(w)=F(bw)/M,\ c=f(0)\) and for \(|c|<1\), \(a=f'(0)/(1-c^2)\). This requires the true **common sea and valence mass** jet, not held gauge-field means from different reference laws. Orient the determinant so its anticipated derivative is positive; obtain vacuum and physical positive diagonal constraints separately.

Schwarz's lemma gives the unit-ball function \(h(w)=(f(w)-c)/(w(1-cf(w)))\), with \(h(0)=a\). By Schwarz–Pick at real \(\pm s\), \(h(\pm s)\ge(a-s)/(1-as)\). For \(v=s(a-s)/(1-as)\), invert the fractional linear map to obtain
\[
 f(s)\ge(c+v)/(1+cv),\qquad f(-s)\le(c-v)/(1-cv).
\]
Constant boundary cases follow by continuity or the maximum modulus theorem. These two bounds are each sharp over bounded real-on-real analytic functions with the specified jet: for \(+s\) take \(h(w)=(a-w)/(1-aw)\); for \(-s\) take \(h(w)=(a+w)/(1+aw)\). Therefore \(v>|c|\) is both sufficient and necessary to guarantee *strict* opposite signs for **every** analytic function consistent with this information; failure does not refute the sign of the physical \(F\). The worst robust margin for the two signs is \(M(v-|c|)/(1-v|c|)\).

With \(u=|F(0)|\) and \(J=dF'(0)\) in physical reference units, the strict sign screen is equivalently
\[
 J>M s^2+(1-s^2)u-u^2/M,\qquad u<M,
\]
by cancellation of \(1+|c|\). The right side grows monotonically with \(M\). This form needs only a certified lower derivative and an upper bound on the displayed concave quadratic over the permitted \(u\) interval, whose maximum is at its clipped vertex \((1-s^2)M/2\). It avoids incorrectly treating the required derivative as monotone in \(u\) across the full interval. Cap consistency still requires \(|a|\le1\) for exact data. At \(s=1/2,\ a=4/5,\ c=1/10\), the abstract sharp two-sided margin is \(2/13\), while a first Taylor truncation with the general geometric tail \(1/2\) certifies neither sign.

## Higher certified jets: exact Schur brackets without a slope grid

If more common-mass derivatives are already available, iterate \(f_0=f\), \(\alpha_j=f_j(0)\) and
\[
 f_{j+1}(w)=\frac{f_j(w)-\alpha_j}{w(1-\alpha_j f_j(w))}.
\]
An exact jet through degree \(L\) determines \(\alpha_0,\ldots,\alpha_L\) by formal Taylor division. A parameter reaching modulus one forces a constant remainder and requires consistent higher coefficients. Otherwise start the interval for \(f_{L+1}(\pm s)\) at \([-1,1]\) and apply the inverse \(t\mapsto(\alpha_j+w t)/(1+\alpha_j w t)\) backward in \(j\). At positive \(w\) it is increasing and at negative \(w\) decreasing; sort both endpoints at each step. This is sharp separately at each target: set the last analytic remainder identically \(+1\) or \(-1\), then reverse with analytic Schur maps, which also reproduces the full supplied jet. Interval-validated uncertain jets can be enclosed conservatively throughout; treating jointly inconsistent intervals as exact inputs is not justified. For example the second parameter after \(c,a\) is
\[
 \alpha_2=\frac{f''(0)/(2(1-c^2))+c[f'(0)]^2/(1-c^2)^2}{1-a^2}
\]
when \(|a|<1\). These sign intervals use the actual physical disk cap (no cap is inferred from the application). A finite-cutoff form does not cover the heavy endpoint, and none of the needed physical light jets is supplied here.
