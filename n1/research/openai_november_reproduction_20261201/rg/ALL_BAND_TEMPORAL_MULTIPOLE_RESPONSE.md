# All-band temporal multipoles with the native heat cushions

This extends [compact-band temporal multipoles](TEMPORAL_MASS_MULTIPOLE_RESPONSE.md) to the two full original AP thermal arcs, outside endpoint collars. It retains the true transfer \(X=X_m\), signed \(Z=\operatorname{Tr}X^N\), original complete grouped source marks and centered scalar mass slot \(H-\bar H\). Use the same near-pole \(m=O(1/\beta)\) mass domain as the [centered scalar donor](../ward/NEAR_POLE_CONNECTED_SCALAR_DENSITY_CONCENTRATION.md) and the [adaptable Schatten clocks](../ward/SIGNED_MASS_HIGH_BAND_LOCALIZATION.md#c-both-arcs-all-except-a-sublinear-endpoint-buffer-adaptable-schatten-clocks). No external spectral filter is applied here.

On a single eligible arc write
\[
 I_s=Z^{-1}\operatorname{Tr}[(H-\bar H)X^{a+s}A X^b B^\dagger X^{c-s}],
 \qquad a+b+c=N.
\]
The active clock widths and half-power offsets from the complete marks are kept, up to decreasing the available cushion by a fixed amount. Every stencil slot must stay on this same arc away from all occupied leaves. Shifting the scalar one unit, with displayed powers held fixed, applies \(\operatorname{Ad}_X\) to both stripped readers. For their commuting increments \(U=\operatorname{Ad}_{X,A}-1\), \(V=\operatorname{Ad}_{X,B^\dagger}-1\), the \(r\)-th difference acts by \((U+V+UV)^r\), with total order at least \(r\).

Let \(h\) be a cushion with \(a+s,c-s\ge h,\ b\ge2h\), and \(h\ge C(r+1)\). For a mark \(A\) and its modular labels \(\xi=\log(\lambda_i/\lambda_j)\), the exact matrix formula is
\[
 X^{h/2}(\operatorname{Ad}_X-1)^k A X^{h/2}
 =g_{h,k}(\operatorname{ad}_{\log X})
       [X^{3h/4}AX^{h/4}+X^{h/4}AX^{3h/4}],
 \quad g_{h,k}(\xi)=\frac{(e^\xi-1)^k}{2\cosh(h\xi/4)} .
\]
Use spectral compression for the identity and pass in the weighted Schatten space. In \(y=h\xi\), \(h^k g_{h,k}(y/h)\) and its first derivative are bounded by a polynomial in \(y\) times \(C_k e^{-|y|/8}\) when \(h\) is large enough for fixed \(k\). The Fourier \(L^1\) bound from \(H^1\) is thus \(C_k h^{-k}\) in either variable. Unitary modular conjugations preserve Schatten norms. Fixed clock offsets can be included in the Fourier multiplier with a fixed reduction in cushion. A centered clock difference inserts \(\sinh\xi\) on the relevant reader and gives one further \(O(h^{-1})\) from the same proof after enlarging the fixed minimum cushion.

Use each of the two weighted marks in Schatten \(N/h\). The donor's Eq. (3) bounds the two right-stage terms by \(Z^{h/N}N^C\) for the actual bounded and electric Casimir groups. In particular its explicit-order Casimir estimate extends to orders \(q=O(N/h)\) up to \(O(N)\); the exponent \(C\) may be fixed independent of the multipole order. Put the scalar factor \((H-\bar H)X^{h/4}\) in Schatten \(4N/h\). Positive Araki–Lieb–Thirring gives the bound
\[
 Z^{h/(4N)}\big(\omega(|H-\bar H|^{4N/h})\big)^{h/(4N)}
 \le C Z^{h/(4N)} V_s\beta^{-1/12}.
\]
Indeed the scalar concentration theorem has norm \(O(V_s)\) and exceptional spectral probability \(\exp[-c V_s\beta^{-1/6}]\) above scale \(C V_s\beta^{-1/12}\); even when \(4N/h=O(N)\) its moment root's tail is negligible since \(V_s=N^3\). Apply Hölder with the exact remaining heat powers \(a+s-3h/4,\ b-h,\ c-s-h/2\). Together the allocated clocks sum to \(N\); all factors of \(Z\) therefore cancel. This yields on either arc
\[
 |\Delta^r I_s|\le C_r V_s\beta^{-1/12} N^{C} h^{-r}.
\]
For profiles given by the discrete adjoint stencil in the compact-band proof, multiply by the original profile's \(\ell^1\) norm. For \(h=N/\operatorname{polylog} N\) the estimate gives prescribed polynomial suppression by choosing a fixed sufficiently high multipole order. For polylogarithmic \(h\) it covers all but polylogarithmic endpoint collars, with a potentially dominant polynomial mark factor. In either regime this is an **absolute** amplitude bound, not the Gram-relative compact-band estimate; it cannot be divided by a missing Ward denominator. There is no assertion for occupied contacts, the uniform mass mode or a derivative of a changed spectral projector.
