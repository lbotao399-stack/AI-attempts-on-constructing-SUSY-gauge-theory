# Sharp low-moment shell support for the common-slope native Ward certificate

Keep the physical one-copy native signed source vector \(f\), the same-history reference law \(\rho_0\), and the same likelihood on both independent histories. This is a replacement for evaluating the calibrated hinge CDF in WARD_NATIVE_COMMON_SLOPE_SHELL_CDF, not a change of Ward reader or estimator. Fix a common slope \(r\) and a dual multiplier \(\lambda\) for either determinant as in that certificate, and let \(v\) be the resulting linear direction on the six raw readings. Let \(Y\) be the true shell tag, and write the likelihood envelope as \(L=\ell_0+(u_0-\ell_0)A\), with \(Y\)-measurable \(\ell_0,u_0,A\), \(u_0\ge\ell_0\), \(0\le A\le1\). In a bin \(B_j\), the capacity measure is \(dM_j=1_{B_j}(u_0-\ell_0)d\rho_0\); let \(C_j=M_j(1)\), and retain each known budget \(q_j=E_{M_j/C_j} A\). Skip zero-capacity bins only if their calibrated extra mass is zero. Assume all nonzero bins partition the retained capacity.

## Exact moment envelope for one bin

Work under its normalized capacity law. Write \(H=E_{\rho_0}[v\cdot f\mid Y]\). Suppose \(l\le H\le u\) with mean \(\mu\) and variance \(\sigma^2\). For each \(0\le q\le1\) and any \(0\le A\le1\) with \(EA=q\), the **sharp** lower expectation among all such scalar moment laws is
\[
 \mathcal L(q;l,u,\mu,\sigma^2)
 =\max\{ql,\ \mu-(1-q)u,\ q\mu-\sqrt{q(1-q)\sigma^2}\}.
\tag{1}
\]
The matching sharp upper bound is \(-\mathcal L(q;-u,-l,-\mu,\sigma^2)\). The degenerate cases \(q=0,1\), \(l=u\), or \(\mu\) at a support endpoint follow immediately. Necessary and sufficient scalar variance feasibility is \(0\le\sigma^2\le(u-\mu)(\mu-l)\).

The support inequality for \(AH\) gives the first term; the support inequality for \((1-A)H\) gives the second. Cauchy–Schwarz and \(\mathrm{Var}(A)\le q(1-q)\) give the third:
\( E(AH)=q\mu+\mathrm{Cov}(A,H)\ge q\mu-\sqrt{q(1-q)\sigma^2}\).
Sharpness does not require a guessed shape for the shell distribution. If \(0<q<1\) and \(l<\mu<u\), set
\[
 d=\min\!\left\{\frac{\mu-l}{1-q},\frac{u-\mu}{q},
 \sqrt{\frac{\sigma^2}{q(1-q)}}\right\},\qquad
 x=\mu-(1-q)d,\quad y=\mu+qd .
\]
Take \(A\) Bernoulli with \(EA=q\) and set the respective conditional means of \(H\), given \(A=1,0\), to \(x,y\). This already gives \(E(AH)=qx=\mathcal L\). It contributes between-group variance \(V_b=q(1-q)d^2\), no more than \(\sigma^2\). For each group with mean \(m\), a point mass at \(m\) has zero variance, and the endpoint law with masses \((u-m)/(u-l),(m-l)/(u-l)\) at \(l,u\) has variance \((u-m)(m-l)\). The weighted sum of the two maximal conditional variances is \((u-\mu)(\mu-l)-V_b\), by the law of total variance (both endpoint laws, mixed together, are the endpoint law with mean \(\mu\)). In both groups mix the point law and endpoint law with the same weight \((\sigma^2-V_b)/((u-\mu)(\mu-l)-V_b)\) on the endpoint law if the denominator is positive. If that denominator vanishes then no remaining variance is needed. This realizes exactly the required variance without disturbing the two means. If an optimal fractional selector measurable solely in \(H\) is wanted, replace \(A\) by \(E[A\mid H]\); it preserves the audit and budget. For a fixed native \(H\) distribution, (1) need not be attained: its exact support is the earlier CDF formula.

## Native use and directed verification

For the actual likelihood moment set in the common-slope dual, a valid lower support in direction \(v\) is
\[
 E_{\rho_0}[\ell_0(v\cdot f)]
 +\sum_{j:C_j>0} C_j\,\mathcal L(q_j;l_j,u_j,\mu_j,\sigma_j^2).
\tag{2}
\]
This is simultaneous over all admitted likelihoods, without an optimized hinge threshold or moment orders 3 and 4. The fixed base term uses the full tape, not a separate coarse observable. Formula (2) is sharp only in the relaxed scalar problem per bin. A common multivariate native likelihood across directions can restrict the moment envelope further; no claim of simultaneous saturation over many directions.

The same expectation \(E_{M_j/C_j} H\) equals \(E_{M_j/C_j}(v\cdot f)\) because capacity is tag measurable. The unprojected signal \(G=v\cdot f\) obeys \(\operatorname{Var}(H)\le\operatorname{Var}(G)\) by Jensen for the conditional variance; any certified support \([l_j,u_j]\) of \(G\) also contains \(H\). Hence one may use original complete row mean/covariance on each capacity bin, without computing the projected shell law. The resulting bound is conservative and valid even when the conditional projection would be costly. One can precompute the six-vector covariance, so a new direction costs only a quadratic form and an interval range bound. Sharper projected or joint-law information can be intersected with (2).

For outward inputs \(l^-\le l,\ u^+\ge u,\ \mu^-\le\mu,\ V^+\ge\sigma^2\), if \(q\) is known exactly the max in (1) with these outward endpoints is safe. The third branch strictly exceeds a rational threshold \(s\) precisely when \(q\mu^- -s>0\) and \((q\mu^- -s)^2>q(1-q)V^+\); no radical evaluation is needed for a single threshold. If the budget is an interval, minimize each safe branch over that interval, or jointly minimize their maximum. For the two support branches the endpoint minima are immediate; for \(g(q)=q\mu^- -\sqrt{q(1-q)V^+}\), convexity gives the endpoint or its single interior minimum, with \(q_*=(1-\mu^-/\sqrt{(\mu^-)^2+V^+})/2\) when \(V^+>0\). This works in the original signed source units, with no division by a pointwise Pfaffian. Preserve the exact native common positive integrated denominator when a normalized numerical margin is reported.

The checker builds rational sharp extremizers across a range of budgets, both support-active regimes and the covariance-active regime; exact implementations reconstruct total mean, second moment, and the optimized directional expectation. This is a sharper information-level audit for native measurements, not a measurement of the unrestricted heavy \((-1/2,4\log N)\) signs or a score-gate closure.
