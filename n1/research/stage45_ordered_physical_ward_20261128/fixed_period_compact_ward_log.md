# The first logarithmic correction in the actual compact ordered Ward integral

Fix a compatible finite period \(N\) with separated sources at \(t=N/3\). Keep all original compact gauge links, the oriented Wilson–Majorana integral, complete clovers, full probe and its two traces, and the thermal seam. Put \(\lambda=4/g^2\). This note treats the limit \(g\downarrow0\) at this fixed period. The constants and remainders are allowed to depend on \(N\).

For an original two-clover source \(O\), including a time difference by linearity, let \(p_O(U,m)\) be its complete Berezin polynomial before integration over the links. Let \(p_m(U)\) be the vacuum polynomial. The source is independent of \(g\) in the pinned bare channel normalization, and \(p_O\) vanishes to second order on the flat gauge set because it contains two curvature factors. Define
\[
 c_O(m,g)=\frac{\lambda}{4}\,
  \frac{\int e^{-\lambda S(U)}p_O(U,m)\,dU}
       {\int e^{-\lambda S(U)}p_m(U)\,dU}.
\]
This is the normalized physical amplitude divided by \(g^2\). Let \(c_O^0\) be its [PR 81 ordered value][ordered] and \(c_O^{\rm h}\) the part from the exact \(\delta_{AB}/N\) central-holonomy covariance in PR 81, equation (4). Then
\[
 c_O(m,g)=c_O^0(m)+
 \frac{\,\mathcal F_{O,N}(m)/A_N(m)-c_O^{\rm h}(m)/3\,}{\log(4/g^2)}
 +o_N\bigl(1/\log(4/g^2)\bigr).
 \tag{1}
\]
Here \(A_N>0\) is the leading vacuum logarithm coefficient below, and \(\mathcal F_{O,N}\) is a finite-part integral over the full noncentral flat set. The proof is uniform with one mass derivative on any compact interval in the pinned \(|m|\le1/2592\) domain. It works directly with \(p_O,p_m\), including at singular and signed background Pfaffians.

## The flat Hessian density

Fix a fine gauge tree on the torus and a root. Tree fixing is an exact successive Haar change of variables; gauge-invariant \(p_m,p_O,S\) then depend only on the root-fixed compact link variables. Their real dimension is \(9V+3\), with \(V=N^4\). In this gauge a flat field is determined by its four commuting \(SU(2)\) holonomies. A noncentral flat field is one with at least one holonomy outside \(\{I,-I\}\). Its flat stratum is smooth of dimension six, given locally by the common axis and four angles.

The real gauge Hessian on the normal directions to this stratum is strictly positive. At a flat field the Hessian is the square of the covariant plaquette differential. The neutral color has four first-cohomology directions. In a constant diagonal frame a charged Fourier mode is the exterior complex of wedging with its twisted fine momentum increments. Some increment is nonzero for every such mode because some adjoint holonomy is nontrivial. Contraction with its dual gives zero charged cohomology. After fixing the tree there are also two residual global conjugation directions from the common axis. The kernel therefore has dimension six, exactly the tangent dimension. On any compact subset avoiding central points the normal Hessian has a uniform gap by continuity.

Let \(r_{\rm n}=9V-3\). Write \(d\nu\) for the positive Laplace density on the noncentral flat stratum. In orthonormal normal coordinates it is the induced volume times the Haar density and
\((2\pi)^{r_{\rm n}/2}(\det H_\perp)^{-1/2}\), with \(H_\perp\) the normal Hessian of \(S\). Define
\[
 B_O(U,m)=\tfrac18\operatorname{tr}
          \left(H_\perp^{-1}\operatorname{Hess}_\perp p_O(U,m)\right)
 \tag{2}
\]
at a flat field. It is the normalized-source insertion of the ordinary normal Gaussian. The factor \(1/8\) includes \(1/4\) from \(g^{-2}=\lambda/4\) and \(1/2\) from the source Taylor coefficient. In particular neither this expression nor \(d\nu\) divides by a background Pfaffian.

Choose the central coordinates described next, and remove radius-\(\epsilon\) neighborhoods of the central points in those coordinates. The finite part in (1) is
\[
 \mathcal F_{O,N}(m)=
 \lim_{\epsilon\downarrow0}
 \int_{\text{noncentral flat},\,r\ge\epsilon}
       [B_O(U,m)-c_O^0(m)\,p_m(U)]\,d\nu(U).
 \tag{3}
\]
The cutoff in each central chart is radial in its constant quaternion array. The subtraction is inside the density. The paired limit exists although the two separately integrated terms generally diverge logarithmically.

## Central coordinates and the logarithmic factor

It suffices to work near identity holonomies. Exact center flips map the other central points to this case and preserve the adjoint sources. A local Coulomb slice before tree fixing has constant quaternion vectors \(p_\mu\in\mathbb R^3\) and real mean-zero transverse link angles \(v\). Write \(U_{x,\mu}=U(p_\mu)\exp(iv_{x,\mu}\cdot\sigma/2)\), where \(U(p)=\sqrt{1-|p|^2}+i p\cdot\sigma\). The differential of its map to the tree gauge is an isomorphism because Hodge decomposition gives gradients, constants, and mean-zero transverse links, and tree fixing removes the gradients. The inverse-function theorem supplies the smooth local gauge chart and positive Haar Jacobian. The dimension of \(v\) is \(n=9(V-1)\).

At every constant array the action is stationary in \(v\) by ordinary lattice translation symmetry and its mean-zero condition. The \(v\)-Hessian \(H_v(p)\) is uniformly positive in a small fixed chart by the gap of the finite nonzero-momentum Wilson Hessian at identity. The toron action itself is exact:
\[
 S(p,0)=2V Q(p),\qquad Q(p)=\sum_{\mu<\nu}|p_\mu\times p_\nu|^2.
 \tag{4}
\]
Indeed the difference of the two quaternion products \(UV-VU\) is twice their imaginary cross product, and
\(UVU^{-1}V^{-1}-I=(UV-VU)U^{-1}V^{-1}\). Taking squared norms gives the Wilson price \(2|p_\mu\times p_\nu|^2\). By shrinking the chart, \(S(p,v)\ge 2VQ(p)+c_N\|v\|^2\). In the chart the flat set is consequently \(v=0,\ Q=0\).

Let \(r=|p|\), \(\omega=p/r\in S^{11}\), and \(\varphi(\omega)=Q(\omega)\). On the sphere, \(\varphi=0\) is the smooth rank-one matrix manifold \((S^2\times S^3)/\{\pm1\}\). Its normal codimension is six. At the representative with only entry \(p_{11}=1\), the angular normal coordinates are the six entries in the other rows and columns, and the quadratic term of \(\varphi\) is their sum of squares. Rotation invariance gives the same nondegeneracy everywhere. Write
\[
 \mathfrak a(\tau)=\int_{S^{11}} e^{-\tau\varphi(\omega)}\,d\omega,\qquad
 \tau=2V\lambda r^4.
\]
Angular normal Taylor expansion gives
\(\mathfrak a(\tau)=\mathfrak l\,\tau^{-3}+O(\tau^{-4})\) and
\(-\tau\mathfrak a'(\tau)=3\mathfrak l\,\tau^{-3}+O(\tau^{-4})\), with \(\mathfrak l>0\). For example, insert \(\tau\varphi\) before applying the same Gaussian normal expansion to obtain the second assertion, whose leading average is three on six real normal directions. Global bounds for both expressions are \(C(1+\tau)^{-3}\), using compactness for \(\tau\le1\).

Let \(J_0(p)\) be the local Haar Jacobian at \(v=0\) times \((2\pi)^{n/2}(\det H_v(p))^{-1/2}\), evaluated in the chosen chart. After the \(v\) integral the vacuum central leading term is
\(\lambda^{-n/2}\int e^{-2V\lambda Q(p)}J_0(p)p_m(p,0)\,dp\). The error from its ordinary Laplace expansion is \(O_N(\lambda^{-1-n/2})\) times the central quartic integral. The leading radial change is
\[
 r^{11}dr=(2V\lambda)^{-3}\,\tau^2d\tau/4 .
\]
Replacing \(J_0(p)p_m(p,0)\) by its value at zero costs only \(O_N(\lambda^{-r_{\rm n}/2})\), because its difference is \(O_N(r)\) and the angular bound is \((1+\tau)^{-3}\). The other part of the flat set also has order \(O_N(\lambda^{-r_{\rm n}/2})\), by its ordinary normal integral. Thus the exact normalized vacuum denominator has expansion
\[
 \int e^{-\lambda S}p_m\,dU
  =\lambda^{-r_{\rm n}/2}[A_N(m)\log\lambda+O_N(1)],
 \quad
 A_N(m)=\frac{\mathfrak l}{4(2V)^3}
      \sum_{\rm central\ charts}J_0(0)p_m(0).
 \tag{5}
\]
At a central field the adjoint operator is gauge equivalent to the flat free operator with the original thermal seam. Its Pfaffian is strictly positive on the stated small mass interval, so \(A_N>0\).

## The harmonic finite part

Here is the central source subtraction needed at the next order. For each constant link array, its clover in a \(\mu\nu\) plane is \(4(p_\mu\times p_\nu)+O_N(r\,|p_\mu\times p_\nu|)\). The relative remainder follows from the same commutator product as in (4), term by term in the four clover loops. In particular \(p_O(p,0)=O_N(Q(p))\), its first \(v\)-derivative is \(O_N(\sqrt{Q(p)})\), and its second \(v\)-derivative is smooth. Uniform ordinary Gaussian integration in \(v\), with the source multiplier \(\lambda/4\), gives the following two leading integrands after the common \(\lambda^{-n/2}e^{-2V\lambda Q}\) is extracted:
\[
 \frac{\lambda}{4}J_0(p)p_O(p,0),\qquad
 B_v(p)=\frac{J_0(p)}8
          \operatorname{tr}\left(H_v(p)^{-1}\operatorname{Hess}_v p_O(p,0)\right).
 \tag{6}
\]
Errors are bounded by \(C_N(\sqrt{Q(p)}+\lambda^{-1/2})\). For the first \(v\)-derivative term, its Gaussian mean vanishes in the leading even Gaussian and the uniform shifted mean is \(O_N(\lambda^{-1})\). For the third Taylor remainder use \(\lambda\mathbb E\|v\|^3=O_N(\lambda^{-1/2})\). The normalizer correction to the first term in (6) is \(O_N(Q(p))\). These estimates follow by scaling \(v=\lambda^{-1/2}w\), using the uniform positive Hessian and the local cubic remainder, and estimating odd terms against the corresponding Gaussian. Restricted-domain tails are exponentially small. Integration of the errors over \(p\) is \(o_N(\lambda^{-r_{\rm n}/2})\). Indeed multiplication by \(\sqrt{Q}\) costs \(O(\lambda^{-1/2})\) after relaxing the quartic exponent by a fixed factor, and the central quartic mass is \(O(\lambda^{-3}\log\lambda)\).

At \(p=0\) the second term in (6) is \(J_0(0)p_m(0)(c_O^0-c_O^{\rm h})\), by the ordinary nonzero-momentum Gaussian. For the first term use its quartic expansion at \(p=r\omega\). Its angular integral, after replacing the smooth factors by their values at zero, is \(J_0(0)p_m(0)c_O^{\rm h}[-\tau\mathfrak a'(\tau)/3]\). To verify this dependence on \(\tau\), the leading curvature product is a fixed linear combination of pairs of \(4(p_\mu\times p_\nu)\). The weight \(e^{-\tau\varphi}\) is invariant under orthogonal column rotations and simultaneous color rotations, so the angular average is diagonal in the six planes and the three colors. Summing those diagonal entries gives a fixed multiple of \(\varphi\). The resulting \(-\tau\mathfrak a'(\tau)\) has leading coefficient \(3\mathfrak l\tau^{-3}\), which identifies the multiplier \(c_O^{\rm h}\) in the same normalization as the ordered limit. In particular the harmonic covariance is \(1/(3V)\) in each color and plane in the \(g^{-2}\) scaling, giving the spatial zero-mode \(\delta_{AB}/N\) after color and spatial sums, exactly as in PR 81.

Subtract \(c_O^0\) times the vacuum integrand. The nonzero-momentum value cancels the corresponding vacuum part. At radius \(r<\epsilon\) the remaining leading angular expression is \(J_0(0)p_m(0)c_O^{\rm h}[-\tau\mathfrak a'(\tau)/3-\mathfrak a(\tau)]\). Its radial integral is explicit:
\[
 \int_0^T \tau^2[-\tau\mathfrak a'(\tau)/3-\mathfrak a(\tau)]\,d\tau
     =-\tfrac13T^3\mathfrak a(T)\ \longrightarrow\ -\mathfrak l/3.
 \tag{7}
\]
All errors caused by replacing the smooth factors by their centered values have limsup at most \(C_N\epsilon\) after multiplication by \(\lambda^{r_{\rm n}/2}\). The toron source error is relatively \(O_N(r)\) times \(\tau\varphi\), and the vacuum and ordinary source errors are relatively \(O_N(r)\) times one. Their common radial estimate uses
\((2V\lambda)^3 r^{12}/(1+2V\lambda r^4)^3\le1\).
At each fixed excluded \(\epsilon>0\), exterior normal integration yields the integral of \(B_O-c_O^0p_m\) in (3). The angular leading coefficient of this exterior subtraction near a center vanishes at \(r=0\) after angular averaging. Its radial density is \(dr/r\) times a smooth function whose angular average is \(O_N(r)\). This follows from the same angular and \(v\) normal expansions, which agree with the full flat normal density since the mixed action Hessian between \(v\) and constant modes is zero at \(v=0\). Thus (3) converges. Taking the exterior limit followed by \(\epsilon\downarrow0\) gives for the full subtracted source coefficient at order \(\lambda^{-r_{\rm n}/2}\) the value
\(\mathcal F_{O,N}-A_N c_O^{\rm h}/3\). Division by (5) proves (1). All bounds can be applied to the mass derivatives of the original finite polynomials and the smooth center coefficients on the stated compact mass interval.

## Effect of the universal part on the Ward ratio

The finite part in (3) includes the full noncentral flat holonomies. A cancellation of the explicitly universal term in (1) would still leave this finite part. Its net sign in the Ward combination has not been established here.

Denote by \(p\) a parameter multiplying the spatial zero-mode electric vector amplitude relative to its full vector value, with the corresponding scalar and magnetic zero-mode relations preserved. The physical compact ordered value is \(p=2/3\), and the unconditioned zero-mode covariance addition has strength \(3(1-p)\). Consequently the term \(-c_O^{\rm h}/3\) in (1), applied to all channels, is the Ward response to \(p\) increasing by \(1/(9\log\lambda)\) at first order. At \(m=0\) this change cancels exactly in the ratio for every fixed period where the ordered denominator is positive: the zero-mode scalar channels are zero, the electric vector shift is constant in time, and the full vector channel is independent of \(p\).

The cancellation also holds for the complete continuum ordered ratio at any fixed scaled mass \(z\). In the [ordered physical-window notation][window], only the spatial zero-mode parts change, so
\[
 c_1=-(2p-1)za,\quad c_2=b+2H,\quad e_2=pb+H,\quad
 e_1'=ze_2,\quad e_2'=-pz^2a-R,\quad c_1'=(2p-1)zb.
\]
The determinant is \(z^2a[H+2p(1-p)b]+(b+2H)R\), and the numerator remains \(z\) times it.

At the nonzero ordered finite-spacing root the universal term is generally retained. Use \(h=N^{-1}\), \(m=\mu h^4\), and the [next-coefficient calculation][next] with its symbols \(\beta_\chi,Q_0,\omega,G_*,V_*\). The leading zero-mode derivatives in its \(C_1,E_1\) become \(18(2p-1)\mu,18p\mu\). The leading \(C_2\) and leading derivative of \(E_2\) do not change with \(p\). At order \(h^2\) in the scaled channels, \(p\) does not enter the constants or derivatives appearing in the determinant since the additional vector term is constant in time and the zero-mode Wilson corrections start at higher order. The difference of the order-\(h^2\) differentiated vector coefficients in the numerator is
\[
 2(\mathcal D E_2)_2-(\mathcal D C_2)_2
   =48J_{\rm th},\qquad
 J_{\rm th}=\sum_{q\ne0}\omega\,(G_*V_*)'\big|_{s=1/3}<0 .
\]
The central difference correction cancels in this combination. The surviving terms come from the difference of the order-\(h^2\) electric and magnetic clover coefficients. Thus
\[
 \left.\frac19\partial_p\mathfrak m_N^{(0)}(m)\right|_{p=2/3,\,m=m_N^{(0)}}
   =-\frac{96\beta_\chi J_{\rm th}}{Q_0}\,N^{-6}+O(N^{-8}).
 \tag{8}
\]
Its leading coefficient is strictly positive and is approximately \(612.60233\). This is the universal portion of the \(1/\log(4/g^2)\) correction to the value of the Ward ratio at the ordered root. It is separate from the finite part in (3). The complete signed ratio expansion follows from (1) by evaluating its finite-dimensional derivative at the full ordered channel vector. On a fixed interval with the positive ordered denominator and nonzero mass slope, the fixed-period compact root moves by minus that full ratio correction divided by the ordered slope, with remainder \(o_N(1/\log(4/g^2))\). Equation (8) makes no claim about the sign of the complete displacement.

[ordered]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md
[window]: ordered_ward_physical_window.md
[next]: ordered_ward_next_coefficient.md
