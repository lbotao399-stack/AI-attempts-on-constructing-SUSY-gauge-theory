# The pure gauge, Faddeev and Haar terms are subleading in the ordered Ward projection

Use the exact local logarithmic transverse chart at the central adjoint vacuum and retain the nonzero periodic gauge momenta as the internal Gaussian variables. In this formal sector the **complete gauge-line self-energy**, including the Wilson pure-gauge bubble and tadpole, the Faddeev determinant and Haar volume, and the [Majorana sea][sea], contributes
\[
 O_M\!\left(\frac{(1+\log N)^2}{N}\right)
 \tag{1}
\]
to the relative order-\(g^2\) coefficient of the original two-contraction Ward mass on \(|m|\le M/N\). The proof uses the exact flat-orbit density to cancel the constant part of the pure gauge polarization. It does not compute the one-loop diagrams connecting the two composite sources to other vertices or set a simultaneous compact remainder.

## The local gauge chart and its complete one-loop Hessian

In fine logarithmic angles \(u\), let \(d\) be the ordinary periodic site gradient, and let \(\mathcal V\) be the mean-zero transverse link space. The local gauge slice is \(\ker d^*=\mathcal H\oplus\mathcal V\), with \(\mathcal H\) the constant link angles. At identity its complement is the image of \(d\) on mean-zero site angles. The map from local site transformations and this slice into links has invertible differential after quotienting the constant site rotations. On this local chart the Haar volume factor on the slice is, up to a constant,
\[
 J(u)=\prod_e j(u_e)\,\det M(u),\qquad
 M(u)=d^*\,\mathcal L(u)\,d_{U(u)}
              \big|_{\{\text{mean-zero site angles}\}} .
 \tag{2}
\]
Here \(j\) is the Haar density of the exponential coordinate, \(\mathcal L(u)\) is the inverse tangent of the exponential map in right or left link coordinates, and \(d_{U}\) is the link variation under site rotations in that same convention. To obtain (2), differentiate the local gauge action in logarithmic coordinates. Its projection to the complement of the slice is \(d(d^*d)^{-1}d^*\mathcal L(u)d_U\). The factors independent of \(u\) can be absorbed into the gauge-orbit measure. The remaining determinant of that square map is precisely the Faddeev factor, positive near identity. The Haar densities on the link variables supply \(\prod j\). The constant site rotations act by simultaneous conjugation and leave the slice, Haar density and Wilson action invariant.

Choose the Gaussian scale in which the coexact quadratic precision is the transverse Wilson Hessian and its inverse is \(\Pi(p)/\widehat p^{\,2}\), omitting momentum zero. At \(u=0\) define the pure gauge one-loop polarization as the Hessian in external slice directions of
\[
 \Gamma_{\rm g}^{(1)}(u)
   =\tfrac12\log\det\bigl(S_W''(u)|_{\mathcal V}\bigr)-\log J(u).
 \tag{3}
\]
The formula includes external directions in \(\mathcal H\) for the zero-momentum test. It is the complete ordinary one-loop propagator insertion on \(\mathcal V\). Indeed the Hessian of the log determinant is the tadpole and the two-cubic-vertex bubble, with their exact finite-dimensional trace signs, and the Hessian of \(\log J\) is the Haar and Faddeev pair of terms. Equivalently expand \(S_W(gA)\) and \(\log J(gA)\) in the finite Gaussian integral. The contractions with two outside lines give the same Hessian inserted between two Gaussian covariances. The first-order mean and cubic one-leg tadpole vanish by global adjoint color symmetry. Consequently there is no extra disconnected one-leg term in this formula.

## The zero-external-momentum cancellation in the same chart

For a constant commuting Cartan angle \(a\), the flat background remains inside the slice. At fixed finite \(N\) take \(|a|\) sufficiently small to keep every charged **nonzero** fine mode invertible. Since the flat action is stationary, its Hessian in exponential coordinates is the link tangent pullback of the physical covariant Hessian. It vanishes on covariant gauge tangent vectors.

For each nonzero Fourier momentum, let \(T_a\) denote the link differential of the exponential and \(D_a\) the gauge tangent in logarithmic coordinates. The full gauge-slice Jacobian in physical link tangent coordinates is the determinant of the columns \([T_aD_a,T_aV]\), where \(V\) is an orthonormal basis of the ordinary transverse slice at this mode. By construction \(T_aD_a\) is the physical covariant gradient. Put \(W=P^\perp_{T_aD_a}T_aV\), an invertible map onto the covariant transverse space. The absolute determinant of the columns is
\[
 \det\bigl((T_aD_a)^*T_aD_a\bigr)^{1/2}\,|\det W|.
\]
The normal Hessian factor on the logarithmic slice is the inverse square root of \(\det(W^* H_{\perp,a} W)\), because the gauge directions lie in the Hessian kernel. The two factors \(\det W\) cancel. This is exactly the orbit Jacobian divided by the normal Gaussian determinant, with the Haar metric already incorporated by \(T_a\). It applies to every nonzero Fourier block. The finite-dimensional constant link block contributes only the determinant of \(T_a|_{\mathcal H}\); no constant gauge site mode or constant normal mode was integrated in (3).

Thus, with the neutral and constant angular factors isolated, the charged part of the combination \(e^{-\Gamma_{\rm g}^{(1)}(a)}\) is proportional to
\[
 \det(T_a|_{\mathcal H})\,\prod_{q\ne0}(\widehat{q+a}^{\,2})^{-2}.
 \tag{4}
\]
The power \(-2\) is the charged complex orbit factor \(+1\) and the three complex transverse Gaussian directions \(-3\). This is the nonzero-mode part of [the exact flat coarea density][coarea]. The differentiations in \(a\) here take place in the original per-link angle, not the full holonomy angle. At zero external momentum, the volume-normalized pure gauge polarization is therefore a multiple of
\[
 h^4\sum_{q\ne0}\partial_{q_\mu}\partial_{q_\nu}\log\widehat q^{\,2},
\]
plus \(O(h^4)\) from the constant-size angular determinant. The infinite-volume integral is zero by translation, with the origin boundary term \(O(\epsilon^2)\). The centered midpoint Riemann error is \(O(h^2(1+\log N))\): the omitted cell is \(O(h^2)\) by the inverse-square singularity, and the Hessian of the displayed integrand on the other cells is \(O(|q|^{-4})\). This proves the same bound for the pure gauge polarization at zero. In particular the Haar and Faddeev terms do not leave a constant gauge mass in this chart.

## Difference bounds and the Ward projection

Write \(\rho(q)=|q|+h\), where torus momenta are centered. The nonzero transverse covariance \(G(q)\), extended by zero on the omitted mode, satisfies the discrete difference estimates \(O(h^j\rho(q)^{-2-j})\) for \(j=0,1,2\). Across the omitted mode the bound follows directly from the neighbor size. The periodic ghost inverse has the same bound. Wilson cubic gauge vertices have at least one derivative at small simultaneous momenta, because their plaquette expansion pairs the linear face curl with its quadratic variation. They are finite trigonometric polynomials, so for the three arguments \(p,q,-p-q\) their norm is at most \(C(\rho(q)+\rho(p+q))\), and their first two external differences have bounds \(Ch,Ch^2\). The quartic vertices are bounded with the same difference bounds. In (2) each derivative of \(M\) carries the outgoing ghost divergence. Its one- and two-insertion vertices thus have an outgoing shifted momentum factor. The remaining vertex is a finite local derivative of the exponential and link action, with bounded external differences.

The cubic bubble's second external difference is bounded by sums of \(h^2\) times
\(\rho(q)^{-2}\rho(p+q)^{-4}(\rho(q)+\rho(p+q))^2\) and the less singular terms in which differences hit vertices. Expanding the square reduces them to the fourth inverse powers and mixed powers of total degree four. Their four-dimensional normalized mesh sums are \(O(1+\log N)\), by weighted arithmetic-geometric mean. The Faddeev bubble has one outgoing derivative at each vertex and obeys the same estimates. The quartic and Faddeev tadpoles are less singular, and the Haar term is local. This proves \(O(h^2(1+\log N))\) for all second external differences of the pure gauge polarization. Lattice coordinate inversion is even at quadratic order in the midpoint field, so the first difference at zero has that same bound. Telescoping from zero therefore gives
\[
 |\Pi_{\rm g}(p)|\le C(|p|+h)^2(1+\log N),\qquad
 |\Delta\Pi_{\rm g}(p)|\le Ch(|p|+h)(1+\log N).
\]
These bounds have the same structure as the fully derived [fermion sea estimates][sea]. The exact same two temporal summations by parts apply to the external clover covariance with this insertion. With the free antiperiodic fermion line supplying spatial exponential decay, the canonically scaled current corrections have order at most \((1+\log N)^2\). The ordered denominator and ratio derivative then give (1).

This completes the gauge-line subdiagram bound in the formal transverse nonzero-mode expansion. It neither updates the compact holonomy asymptotics at order \(g^2\) nor controls the other connected composite-source corrections.

[sea]: ward_fermion_sea_polarization.md
[coarea]: flat_holonomy_finite_part.md
