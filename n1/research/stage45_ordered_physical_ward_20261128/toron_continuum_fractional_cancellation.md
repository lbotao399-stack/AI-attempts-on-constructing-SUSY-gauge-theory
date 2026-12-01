# The leading continuum fractional toron Ward residual is a radial divergence

In the central toron boundary layer, the ordinary normal fluctuation integral omits the constant Fourier modes. The harmonic quartic toron integral supplies a separate source term. At the first fractional order these two contributions to the **continuum** separated Ward residual cancel for the full probe, at every bounded scaled mass \(z\). Their sum is an exact radial divergence. This differs from setting the harmonic source or its gauge force to zero. On the actual fixed-period compact expansion of [the fractional source calculation][fractional], the same cancellation and the first Wilson correction give
\[
 \zeta_N(z/N)=
  -12\sqrt{2\pi}\,
   \frac{z^2 F_{|z|}(1/3)e_2^{\rm cont}(1/3,z)}
        {N^2\,\Delta(z)}
  +O_M\!\left(\frac{1+\log N}{N^3}\right), \qquad |z|\le M ,
 \tag{1}
\]
for the coefficient \(\zeta_N\) of \(g/\log(8N^4/g^2)\) in the unscaled Ward ratio. Here \(e_2^{\rm cont}\) and \(\Delta\) are its ordered complete continuum electric vector trace and determinant, and
\[
 {\cal I}=\int_0^\infty \tau^{7/2}
       \int_{S^{11}}\det(X_0,X_1,X_2)^2 e^{-\tau Q(X)}\,d\omega\,d\tau>0 .
\]
The angular Laplace coefficient \(\mathfrak l\) satisfies \({\cal I}/\mathfrak l=\sqrt{\pi}/8\), as evaluated below. The leading term is strictly negative for each fixed nonzero \(z\). On the narrower ordered-root interval the sharper zero-mass bound in [the fractional source calculation][fractional] applies. Neither bound is a uniform expansion in the coupling or a simultaneous comparison in the critical shifted bare mass.

## Same spin tensor in the two continuum sectors

Use the scaled constant quaternion coordinate \(\theta=2Np=rX\) with \(X\) on \(S^{11}\). Then \(Q(\theta)=\sum_{\mu<\nu}|\theta_\mu\times\theta_\nu|^2\), and the central toron weight is exactly \(e^{-Q(\theta)/(2g^2)}\) by the quaternion action. Its per-link Pauli angle is \(h\theta+O(h^3|\theta|^3)\) with \(h=N^{-1}\). The cubic coordinate correction does not affect the degree-two inverse compared below, and enters a harmonic clover only at relative \(O(h^2)\) in its degree-four correction. In continuum units the constant curvature is \(F_{\mu\nu}(\theta)=\theta_\mu\times\theta_\nu\), and the two clovers carry \(g^{-2}\). Let \(r_0=(2n+1)\pi\) denote an AP temporal frequency, \(G=(z+i r_0\gamma_0)^{-1}\), and
\[
 {\cal W}(G)=\sum_{\alpha<\beta}
   (\gamma_\beta G\gamma_\alpha-\gamma_\alpha G\gamma_\beta)
           G\Gamma_{\alpha\beta}.
\]
This spin matrix acts on the same four-component space as the original lattice contractions. The final spinor trace includes the common sign from \(C^{-1}\Gamma_{\alpha\beta}^{T}=-\Gamma_{\alpha\beta}C^{-1}\).

For the ordinary normal coefficient of degree two in \(\theta\), the angular trace of the background Hessian is the average of the twelve single-axis derivatives in color and coordinate. Each test direction is a flat Cartan background. Its **full** flat continuum source has zero separated residual \(\partial_s S_0+z\chi\), by covariant Bianchi and the two free equations of motion at each opposite spatial momentum pair. The ordinary normal Gaussian omits the constant integer Fourier mode in both charged colors. Its residual is exactly minus the separated contribution of that removed mode.

For one charged color in a flat test, the removed mode carries four-momentum \(p=\pm a\). Its normalized vector covariance is \(\Pi(p)/p^2\). In the current divergence, the gauge equation term is \(-\gamma_\nu D_\mu F_{\mu\nu}\lambda\), giving \(+p^2\gamma_\nu A_\nu\lambda\) on a transverse mode. Contracting with a probe plane \((\alpha,\beta)\) cancels this \(p^2\) against the covariance and gives
\(-i(p_\alpha\gamma_\beta-p_\beta\gamma_\alpha)\). The longitudinal projection also cancels from the plane difference. The fermion opposite charge has shifted resolvent
\[
 G(p)=[z+i r_0\gamma_0-i\gamma\cdot p]^{-1}
       =G+iG(\gamma\cdot p)G+O(p^2).
\]
The two temporal phases multiply to the unshifted antiperiodic phase. The term linear in \(p\) cancels between charges. The degree-two term has the spin product just displayed, with \(p_\alpha p_\nu\). Summing the two charges and averaging the four coordinate axes replaces this by \(r^2\delta_{\alpha\nu}/2\); the three choices of Cartan axis give the same value. Thus the ordinary normal residual at degree two, after taking the minus of the removed mode contribution and the ordered trace sign, is
\[
 +\tfrac12 r^2\,\operatorname{tr}(\Gamma_i{\cal W}(G)),
 \qquad \Gamma_1=I,\quad\Gamma_2=\gamma_0.
 \tag{2}
\]
This uses the complete original probe with both electric and magnetic planes.

For the harmonic actual toron, use the [quadratic harmonic residual][fractional]. The color contraction at the same spin factor is
\[
 E_\nu=\sum_\mu[\theta_\mu,[\theta_\mu,\theta_\nu]]
       =-\tfrac12\nabla_{\theta_\nu}Q .
\]
Under angular averaging the two-form tensor of
\(E_\rho\cdot[\theta_\nu,F_{\alpha\beta}]\) is its antisymmetric delta tensor times \(\sum_\nu|E_\nu|^2/12\). The two harmonic clovers supply their \(g^{-2}\) factor. Thus this sector contributes
\[
 -\frac{|\nabla Q|^2}{48g^2}\,
       \operatorname{tr}(\Gamma_i{\cal W}(G))
 \tag{3}
\]
after the angular average. In (2) the missing fluctuation has been removed from the ordinary normal Hessian. In (3) the non-Abelian constant field is integrated with the true quartic toron law. Their normalization factors are therefore different before addition.

## Exact radial cancellation and first lattice correction

In twelve Euclidean variables \(\Delta Q=12|\theta|^2\). Indeed
\(|\theta_\mu\times\theta_\nu|^2=|\theta_\mu|^2|\theta_\nu|^2-(\theta_\mu\cdot\theta_\nu)^2\)
has Laplacian \(4(|\theta_\mu|^2+|\theta_\nu|^2)\), and each coordinate appears in three pairs. Consequently the sum of the scalar weights of (2) and (3) is
\[
 \left(\frac{r^2}{2}-\frac{|\nabla Q|^2}{48g^2}\right)e^{-Q/(2g^2)}
   =\frac1{24}\operatorname{div}\!\left(\nabla Q\,e^{-Q/(2g^2)}\right).
 \tag{4}
\]
Integrating over \(r\le\delta\) leaves the boundary
\[
 -\frac{\delta^{14}}6\,\mathfrak a'\!\left(\frac{\delta^4}{2g^2}\right)
      =O_\delta(g^8)
\]
with \(\mathfrak a(\tau)=\int_{S^{11}} e^{-\tau Q}\) and
\(\mathfrak a'(\tau)=O(\tau^{-4})\). The common leading radial power is \(g^6\), so this boundary contains no \(g^7\) coefficient. Equivalently with the angular cutoff removed the paired Mellin coefficient is zero:
\[
 \int_0^\infty\tau^{5/2}
 \left[\tfrac12\mathfrak a(\tau)
 -\tfrac{\tau}{24}\int_{S^{11}}|\nabla Q|^2 e^{-\tau Q}\right]d\tau
 =-\tfrac23[\tau^{7/2}\mathfrak a'(\tau)]_0^\infty=0 .
\]
This follows either from (4) or from \(\Delta_{S^{11}}Q=12-56Q\). The fixed spin factor in these expressions can be Fourier summed in time, or projected before the radial cancellation. Multiplication by a smooth common toron prefactor changes neither this fractional coefficient nor the cancellation, because its constant term multiplies (4), its linear term is zero by color, and a quadratic term multiplying the degree-zero continuum source residual is zero. Degree-zero ordinary and harmonic source residuals vanish separately at separated times.

For the lattice comparison write \(h=1/N\), \(z_{\rm p}=N\log(1+z/N)\). The ordinary normal residual of degree two along any of the twelve flat test axes equals the continuum coefficient at \(z_{\rm p}\) times \(1-zh\), with error \(O_M(h^2)\). This follows from the modewise pole comparison of [the flat finite-part proof][flat], with two axis derivatives. For the deleted mode use the compensated kernel of [the fractional source proof][fractional]; on a spatial axis its rescaled quadratic denominator cancels against the constant omitted-mode term in an even analytic function, and on the time axis the omitted integer term is a single explicit contact subtraction. The expansions in \(h^2\), and two axis derivatives on a small bounded angle interval, have the same summable exponential weights on the other spatial modes. The central time difference contributes \(O(h^2)\) in physical units. These estimates also apply to the ordinary center value \(S+z_{\rm p}C\). Thus a quadratic scalar prefactor from the vacuum weight costs \(O_M(h^2(1+\log N))\) against that degree-zero residual.

For the harmonic pair the degree-zero temporal Wilson inverse is the exact one-dimensional pole at \(z_{\rm p}\), with wave factor \(1/(1+zh)\). The resulting separated degree-zero residual in \(S+z_{\rm p}C\) is \(O_M(h^2)\) by the central difference. At degree two in the angle, the first-order-in-\(h\) Wilson comparison has one non-flat term. Put \(L=\gamma_\mu D_\mu\) for the continuum Dirac kinetic operator on the constant background, and \({\cal F}=\sum_{\mu<\nu}\Gamma_{\mu\nu}J(F_{\mu\nu})\). Then \(L^2=D_\mu^2+{\cal F}\) and the scaled Wilson inverse through order \(h\) is
\[
 (1-zh)(z_{\rm p}+L)^{-1}+\tfrac h2 I
          -\tfrac h2 (z+L)^{-1}{\cal F}(z+L)^{-1}.
 \tag{5}
\]
This follows from \(-hD_\mu^2/2=-hL^2/2+h{\cal F}/2\), and
\((z+L)^{-1}L^2(z+L)^{-1}=(I-z(z+L)^{-1})^2\). The contact term \(hI/2\) has no separated effect. The exact degree-two comparison of (5) to the finite Wilson time-mode sum has error \(O_M(h^2(1+\log N))\), also after a scaled time derivative. To see this, use the exact temporal vertices
\(\gamma_0\cos(hr_0)-i\sin(hr_0)\), \(h(-\cos(hr_0)+i\gamma_0\sin(hr_0))/2\) and the constant spatial vertices in [the fractional proof][fractional]. The \(\theta^2\) inverse coefficient is a sum of three resolvents and two linear vertices, or two resolvents and one quadratic vertex. In low temporal modes the resolvent remainder after the first \(h\) term is \(O_M(h^2|r_0|)\), the linear vertex remainder is \(O(h^2r_0^2)\) and the quadratic remainder is \(O(h^2|r_0|)\). Thus each product remainder is \(O_M(h^2/|r_0|)\) with first discrete frequency difference \(O_M(h^2/|r_0|^2)\). These follow by one further derivative of the same scalar sine and cosine Taylor formulas and inverse identity. After one scaled derivative, the bound on the first difference is \(O_M(h^2/|r_0|)\). One AP summation by parts at the separated time gives the logarithmic bound. In the highest lattice modes each inverse is \(O(h)\), and the product and its differentiated first difference have sizes \(O(h^3)\) and \(O(h^3)\), respectively, on a smooth high-frequency cutoff. Their temporal sums have the same \(O(h^2)\) bound by summation by parts. The continuum high tail starts at \(|r_0|\simeq h^{-1}\) and its \(r_0^{-3}\) terms, or \(h r_0^{-2}\) terms, satisfy the same bound using one summation by parts when differentiated. The central-difference replacement of continuum differentiation costs \(O(h^2(1+\log N))\) by this frequency argument as well. Constant clover higher-degree corrections are \(O(h^2)\) relative to the physical curvature, because all four leaves make the constant clover even in the exponent.

The contribution of the last term of (5) to the harmonic **scalar and vector traces** is explicit. Write \(G=a+b\gamma_0\), with \(a=z/(z^2+r_0^2)\), \(b=-ir_0/(z^2+r_0^2)\), and let \(M_\tau\) be the common angular moment of the squared determinant of three distinct \(X_\mu\) vectors. For a magnetic middle plane \(B\), \(G\Gamma_B G=(a^2+b^2)\Gamma_B+2ab\gamma_0\Gamma_B\). For an electric middle plane the coefficient is \((a^2-b^2)\Gamma_B\). The trace and color product on each ordered coordinate triangle is \(4M_\tau\) with the same permutation signs as in [the exact scalar cancellation][fractional]. Counting the middle-plane and sink choices gives the four corrections \((c_1,e_1,c_2,e_2)\), apart from their common radial and fractional prefactors,
\[
 hM_\tau\,(48a^2,\ 24a^2,\ 0,\ -24ab).
\]
Their canonical residual \(S+zC\) therefore has second spin trace zero. The first, using \(i r_0 ab+za^2=z/(z^2+r_0^2)\), is \(48hM_\tau z/(z^2+r_0^2)\). Replacing \(z\) with \(z_{\rm p}\) there modifies only the \(O(h^2)\) error. The angular determinant weight \(M_\tau\) vanishes to order four in the normal coordinates of the rank-one cone. Its fractional radial integral is finite, with absolute constant independent of \(N\). Thus this residual is \(O_M(h|z|)\) in the first channel and zero in the second to first order in \(h\).

The continuum fractional coefficients from (2)–(4) cancel after the common \(1-zh\). The angle weights of the Pauli residual are positive multiples of the squared determinant of any three distinct toron vectors. To track its normalization in the radial integral, use the physical radius and put \(T=(2g^2)^{-1}\). Then
\[
 \int_0^\delta\frac{r^{17}}{g^2}
        \int_{S^{11}}\det(X_0,X_1,X_2)^2
                    e^{-Tr^4Q(X)}\,d\omega\,dr
 =\tfrac12 T^{-7/2}{\cal I}+O_\delta(T^{-4}).
\]
This follows from \(\tau=Tr^4\). The angular moment vanishes to order four normal to the rank-one locus, so its large-\(\tau\) decay is \(O(\tau^{-5})\) and \({\cal I}\) converges absolutely. Dividing by the vacuum radial term \((\mathfrak l/4)T^{-3}\log T\) gives \(2\sqrt2\,{\cal I}/\mathfrak l\) in the \(g/\log T\) coefficient. Replacing \(\log T\) by the earlier \(\log(8N^4/g^2)\) changes only the next inverse logarithm at fixed period.

Hence the Pauli term gives \((96\sqrt2{\cal I}/\mathfrak l)hzF_{|z|}\) in the first residual trace and zero in the second, at this fractional order. Its remaining lattice residual is \(O_M(h^2(1+\log N))\) by the estimates above. In the Ward projection the first trace enters with \(-\tau_2/\delta\). The ordered \(\tau_2\) is \(z e_2^{\rm cont}+O_M(h)\) canonically and the determinant is \(\Delta(z)+O_M(h)\), with positive lower margin, by the [physical-window calculation][window]. The ratio's base difference from \(z_{\rm p}\) is \(O_M(h^2)\), so the derivative of its denominator costs only \(O_M(h^2(1+\log N))\) in the scaled ratio, using the fractional vector bounds. Dividing the whole coefficient by \(N\) proves (1).

## Exact determinant moment

The simplex eigenvalue density in [the radial toron calculation][radial] also evaluates the constant in (1). The mean squared minor of a specified triple of columns is one fourth of \(\lambda_1\lambda_2\lambda_3\), by Cauchy–Binet and column permutations. In the variables \(q=Q(X),u=\lambda_2+\lambda_3\) of that calculation it weighs the previous density by \((1-u)(u^2-u+q)/4\). The resulting density for the one-triple moment, divided by \(\mathfrak l\), is
\[
 f_D(q)=
 \begin{cases}
 f_*(q)-q^3/27+7q^2/108-2q/81+2/729,&0\le q\le1/4,\\
 2f_*(q),&1/4\le q\le1/3,\\
 0,&q>1/3,
 \end{cases}
 \qquad
 f_*(q)=\frac{(1-3q)^{3/2}(9q-2)}{729}.
\]
For example this follows by integrating
\((1-4u+3u^2+q)(1-u)(u^2-u+q)/2\) between the two boundaries for \(u\). Near zero \(f_D(q)=q^4/64+O(q^5)\), as required for absolute convergence. Integration over \(\tau\) gives
\({\cal I}/\mathfrak l=\Gamma(9/2)\int_0^{1/3} f_D(q)q^{-9/2}\,dq\).
With \(w=q^{-1}-3\), an antiderivative for \(f_*(q)q^{-9/2}\) is
\[
 \frac1{729}\left(\frac47w^{7/2}-\frac65w^{5/2}\right).
\]
On the lower interval the remaining antiderivative is
\[
 \frac2{27}q^{-1/2}-\frac7{162}q^{-3/2}
 +\frac4{405}q^{-5/2}-\frac4{5103}q^{-7/2}.
\]
The singular powers cancel in their sum at zero. Evaluating the two intervals at \(1/4,1/3\) gives \(2/105\), and \(\Gamma(9/2)=105\sqrt\pi/16\), proving \({\cal I}/\mathfrak l=\sqrt\pi/8\).

## Replay

Run `OPENBLAS_NUM_THREADS=1 python3 -I -B verify_toron_radial_ward_match.py`. The replay checks the actual two charged removed-mode spin tensors to second order in the flat angle, the angular Pauli trace by signed permutations, and the quartic Laplacian. The radial cancellation and finite-volume estimates follow from the analytic identities.

[flat]: flat_holonomy_finite_part.md
[fractional]: compact_toron_ward_first_fractional.md
[window]: ordered_ward_physical_window.md
[radial]: compact_toron_fractional_term.md
