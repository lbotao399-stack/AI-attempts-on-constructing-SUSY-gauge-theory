# X3: three positive native masses bracket the critical reduced coefficient

Use the actual adjoint AP half-overlap, original strict collar and original gauge measure at the chosen X3 coupling. Fix a mass-independent measurable subset \(E\) of a true nullity-\(q\) sector, and let \(a=t^2>0\) with \(t\) the original homogeneous GW mass, \(D_t=tI+(1-t)D\). A mass-independent bounded nonnegative gauge weight can be included in every integral. No substitution of the massive measure for the vacuum is made.

Every true nonzero singular quartet below 1 contributes \(s_j+a(1-s_j)\), \(s_j=\sigma_j^2\), by the overlap circle; unit slots contribute one. Exact zero quartets are separately saturated. Thus, exactly at a fixed cutoff,
\[
 F_E(a)=a^{-q/4}\int_E p_t\,d\mu
       =\int_E\prod_j[s_j+a(1-s_j)]\,d\mu
       =\sum_{\ell\ge0} b_\ell a^\ell,\qquad b_\ell\ge0.
\]
In particular \(b_0\) is the actual reduced sector weight and \(b_1\) the original homogeneous one-quartet deletion coefficient, the critical inverse-square pressure numerator. All nonzero singular values enter including the arbitrarily small ones. The restriction \(E\) may include multiple very low quartets cut by a fixed spectral threshold, but must not be reselected between the three evaluations. Mode-specific marks need an explicitly matched tagged identity and do not follow by replacing the gauge weight with a mass-dependent one.

## Sharp orientations at three positive evaluations

For fixed \(0<\rho<1\), use
\[
 Q_{\rm lo}=\frac{F_E(\rho a)-F_E(\rho^2a)}{(\rho-\rho^2)a},
 \qquad Q_{\rm hi}=\frac{F_E(a)-F_E(\rho a)}{(1-\rho)a}.
\]
The contribution of degree \(\ell\ge1\) to \(Q_{\rm lo}\) is exactly \(\rho^{\ell-1}\) times its nonnegative contribution to \(Q_{\rm hi}\). In particular
\[
 \max\{0,(Q_{\rm lo}-\rho Q_{\rm hi})/(1-\rho)\}
 \le b_1\le Q_{\rm lo}.
\]
The lower estimate cancels the constant and quadratic powers exactly; degrees \(\ell\ge3\) have negative sign. The upper estimate drops only nonnegative higher-degree contributions. The width before clipping the lower bound is exactly \(\rho(Q_{\rm hi}-Q_{\rm lo})/(1-\rho)\), so agreement is checkable directly from the same positive-mass evaluations. All three computations use the same original gauge histories and the same sector; divide the final bounds by \(VZ_0\) for the critical pressure units. No \(a\to0\) extrapolation is needed for these finite-cutoff inequalities. Exact 2,800 polynomial cases checked the orientations by integer cross-products.

## What this addresses

In the original massive law, put \(\pi_j=a(1-s_j)/(s_j+a(1-s_j))\). Expansion assigns independent conditional tags to the quartet factors on a fixed field. Then \(a^{q/4+1}b_1=\int_E p_t \Pr(\text{exactly one tag}\mid U)\,d\mu(U)\). If \(m\) of the nonzero quartets have \(\sigma_j\le\eta t\) with \(\eta<1\), the tag probability is at most \(m\eta^{2(m-1)}+\eta^{2m}\); a single nearzero quartet consumes no additional power by itself. The three-mass criterion gives another way to test that same exact physical coefficient without presuming rarity or estimating a naked massless inverse. A uniform useful bound on the normalized pressure, particularly in the single-ultrasoft band and with the actual local source marks, remains open. No score change.
