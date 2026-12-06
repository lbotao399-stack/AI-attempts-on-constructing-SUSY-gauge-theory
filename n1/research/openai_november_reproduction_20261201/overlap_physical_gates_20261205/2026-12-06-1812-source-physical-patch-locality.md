# Conditional locality of the actual massless quadratic amputation near a finite native patch

Fix a finite set of variable Wilson links \(S\) in a flat AP identity exterior. Use the original cap, collar, and Haar–Wilson law on this conditional fiber; all exterior links are pinned, and the patch includes the identity configuration in its admitted support. Work at blocking width \(b=1\), so no replacement of a retained coarse field is involved. Let \(D_0\) be the free AP overlap, \(D_U\) the actual native overlap, \(S_0=D_0^{-1}\), \(p_U=\operatorname{Pf}(C D_U)\ge0\), and \(Z=\int p_U\,d\nu\), where \(\nu\) is the conditional Haar–collar–Wilson weight (not normalized, and including its actual cap). The amputation is the inverse of \(G=Z^{-1}\int p_U D_U^{-1}d\nu\) defined via the literal polynomial two-source coefficient, not an average of individual inverses at Pfaffian zeros.

Let \(W(x)=e^{-a d(x,S)}I\) for a fixed small \(a>0\). The gapped native Wilson sign difference, using the finite link support between endpoint resolvents, gives \(\Delta_U=D_U-D_0=W K_UW\) with \(\sup_U\|K_U\|\le C_S\) independently of ambient volume. Indeed each sign-integral kernel factors across the endpoint support and each Wilson resolvent decays in distance to it, with \((g^2+t^2)^{-1}\) integrable in the product; decrease the exponent to make the residual kernel Schur summable. The free four-dimensional AP dispersion gives uniform \(\ell^1\to\ell^2\) column bounds of \(S_0\): the normalized sum of \(h(p)^{-1}\) is bounded and AP removes exact zeros. Consequently \(\|S_0 W\|,\|W S_0\|\) are bounded uniformly, and \(\|S_0\Delta_U\|_1\le C_S\) by \(\|W\|_1\le C_S\). Constants are for fixed finite support; no ambient chart is invoked.

There is a uniform *raw* bound \(\|p_U W D_U^{-1}W\|\le C_S p_0\), \(p_0=\operatorname{Pf}(C D_0)>0\). To see it, use unit vectors \(v,w\) and the auxiliary skew rank-two source \(\xi[(Wv)(Ww)^T-(Ww)(Wv)^T]\) in \(CD_U\). The absolute Pfaffian on the unit \(\xi\)-circle is bounded by \(p_0 e^{C_S}\), via the determinant inequality \(|\det(I+T)|\le e^{\|T\|_1}\), the preceding trace-norm bound, and \(\|S_0 C^{-1} W\|\le C_S\). Cauchy's coefficient bound gives the desired estimate of the degree-one cofactor, including at exact zeros of the raw Pfaffian. Unit tests can be taken complex so the bound controls the operator norm; all charge matrices commute with scalar \(W\).

The identity neighborhood of the patch with each link displacement \(O((1+\sqrt\beta)^{-1}/(1+|S|))\) has \(\|S_0\Delta_U\|_1\le1/2\), \(p_U\ge c p_0\) by the convergent log determinant bound and orientation, Wilson cost \(\beta S_W\le C_S\), and collar and Haar cost at most \(C_S\log(2+\beta)\). Thus \(\int d\nu/Z\le C_S(2+\beta)^{C_S}/p_0\), using a \(\beta\)-independent upper bound of the raw fiber weight. Pinning flat exterior means the constant exterior weight cancels from this comparison.

The exact second resolvent identity applied before gauge integration now yields
\[
 G-S_0=S_0 W K_{\mathrm{eff}} W S_0,\quad
 K_{\mathrm{eff}}=Z^{-1}\int\!\left(-p_U K_U+K_U[p_U W D_U^{-1}W]K_U\right)d\nu ,
\quad \|K_{\mathrm{eff}}\|\le C_S(2+\beta)^{C_S}.
\]
The equality extends to singular histories at the raw two-source level: in the native charge/index convention any nonempty kernel has dimension at least four, so both vacuum and two-source raw terms vanish there. On invertible histories the identity is ordinary algebra. The exact original overlap circle still gives \(\Re G=I\) and \(\|G^{-1}\|\le1\) on this nonzero conditional vacuum.

Apply the same second inverse identity to \(F=G^{-1}\) relative to \(D_0\):
\[
 F-D_0=W\left[-K_{\mathrm{eff}}
  +K_{\mathrm{eff}} W S_0 F S_0 W K_{\mathrm{eff}}\right]W .
\]
Thus the *averaged then amputated* quadratic kernel differs from the free local operator by a correction exponentially localized in both arguments about the actual finite patch,
\[
 \|P_x(F-D_0)P_y\|\le C_S(2+\beta)^{C_S}
  e^{-a[d(x,S)+d(y,S)]}.
\]
This is a result for the original conditional source polynomial and its actual positive Pf vacuum, not the terminal auxiliary mass law. It does not extend to a generic pinned exterior (which may have zero conditional massless vacuum), sparse many-patch density, interacting ambient measure, higher connected vertices, or blocking widths increasing with the cutoff. At \(\beta=4\log N\) the fixed-patch coefficient bound is polynomial in \(\log N\), not claimed uniformly bounded. It supplies no new score.

Independent algebra/charge audit checked both second resolvent identities, the skew rank-two coefficient bound using the oriented holomorphic Pfaffian, and the raw extension at original AP singular strata.

The bilateral estimate measures distance from the variable-link union. For fixed patch diameter it also implies mutual-distance decay (with that diameter in the constant); it does not control the distance between far-separated points both lying inside a growing patch.
