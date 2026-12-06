# B02: growing positive block of continuous endpoint-amplitude superpositions

Continue B02_NATIVE_STRICT_FINITE_PROFILE_GRAM_0912.md with the same literal ordered dual-top insertion, the original collar-times-Wilson law, crossing Pfaffian and ordered slots, on spatial \(2^3\), even AP time \(T\ge4\). Keep one cut at its common fixed profile. At the other cut use the actual profile \(\sqrt t\,B\) at spatial link size \(\varepsilon=\beta^{-1/2}\), with \(t\) in a fixed interval \(I=[t_0,t_1]\subset (0,\infty)\). All other profiles can be fixed. The true unnormalized cut-kernel errors in 0912 are uniform on this compact interval, since the rooted graph, cut saddle clipping and overlap contour constants there depended only on an upper profile bound, not a profile separation. Write \(K_\beta(t,s)\) for the actual two-seam color kernel after the same positive half-only congruence and common normalization as 0912. Its leading feature Gram \(K_0(t,s)\) obeys
\[
 \sup_{t,s\in I}\|K_\beta(t,s)-K_0(t,s)\|
 \le C\beta^{-1/2}(1+\log\beta)^C
\]
uniformly in even \(T\), in the fixed spatial volume, using the pointwise native estimate of 0912. In particular Lebesgue superpositions in \(t\) have an absolute operator perturbation at most \(|I|\) times this bound. No diagonal-pair-dependent partition is divided out.

## Matched polynomial block and quantitative native sign

Use the two independent transverse color vectors \(u,v\) of 0912. Denote \(w_1=u,w_2=v,w_3=u\times v\), and \(d_1=d_2=1,d_3=2\); take the three corresponding fixed-cut color duals \(\ell_r\), \(r=1,2,3\), realized in the fixed-cut feature space. For two-seam tensor amplitude \(X(t)\) define
\[
 h_{jr}(t)=e^{-t\|B\|^2/2}t^{d_j/2}
       (w_j^\mathsf{T}\otimes\ell_r)\,X(t).
\]
On \(I\) this pointwise coordinate change has bounded norm and inverse. Define \(E_m\) by requiring each of its nine \(h_{jr}\) to be a polynomial of degree at most \(m-1\), using its full inverse to realize \(X(t)\). This is a \(9m\)-dimensional space, with ordinary Lebesgue superpositions over a continuum of actual endpoint values.

Let \(\Phi_X=\int_I\Phi(t)X(t)\,dt\) be the leading two-cut feature image. Test \(\Phi_X\) with the 0912 invariant polarization of
\[
 (x\cdot u(Y))|u(Y)|^{2k},\quad
 (x\cdot v(Y))|u(Y)|^{2k},\quad
 (x\cdot[u(Y)\times v(Y)])|u(Y)|^{2k}
\]
in the variable cut and with the fixed-cut dual for \(r\). Symmetrized tensor multiplication is an orthogonal projection of an ordinary tensor product, so the norm of each polarization is bounded by \(C_0 C_1^{2k+d_j}\): realize the fixed polynomials with fixed tensors and tensor the \(k\) quadratic factors before symmetrizing. Consequently
\[
 \left|\int_I t^k h_{jr}(t)\,dt\right|
 \le C_2 D^k\sqrt{(2k+d_j)!}\,\|\Phi_X\|,
 \qquad 0\le k<m .
\]
The inverse powers of the fixed nonzero \(|u|\) and constants from the other cut are absorbed in \(D,C_2\).

For an arbitrary polynomial \(h\) of degree at most \(m-1\), the coefficient vector of each normalized shifted Legendre polynomial \(L_q(t)\), \(q<m\), in the powers of \(t\) has \(\ell^1\) norm at most \(C_I^m\). Indeed the shifted Legendre polynomial on \([0,1]\) has coefficients \((-1)^{q-j}\binom qj\binom{q+j}j\); normalizing multiplies by \(\sqrt{(2q+1)/|I|}\) and substituting \((t-t_0)/|I|\) changes the bound by an exponential depending only on \(I\). Parseval in this finite orthonormal basis and the raw moment estimates therefore imply
\[
 \|X\|_{L^2(I)}^2\le C_I'{}^{\,m}(2m)!\|\Phi_X\|^2.
\]
Here the finite number of color components, factors of \(m\), and fixed coordinate bounds are absorbed in \(C_I'>1\); \(2k+d_j\le2m\). Thus the leading Gram on \(E_m\) has gap at least \(1/[C_I'{}^{\,m}(2m)!]\).

In particular, for any fixed \(0<\eta<1/4\), choose \(m=\lfloor\eta\log\beta/\log\log\beta\rfloor\) for sufficiently large \(\beta\). The inverse gap has logarithm at most \((2\eta+o(1))\log\beta\) by Stirling, strictly below the exponent \(1/2\) of the native approximation error. Therefore the true finite-\(\beta\) Gram on \(E_m\) is strictly positive, with gap at least half the above lower bound in the stated normalization, uniformly even \(T\). This improves the fixed-number-of-profiles result to an explicitly diverging dimension under the true running coupling, though the spatial side is still fixed.

## Ordinary sourced observables

The amplitude integral can first be implemented by finite positive-weight quadrature of the full matrix in a basis of \(E_m\). At each given \((\beta,T)\) this approximates every entry arbitrarily closely, since the actual finite-\(\beta\) kernel along these smooth profile curves is continuous (the capped smooth collar and donor gap are unchanged). The real gap makes the quadrature positive once fine enough. At each discrete node, replace the point restriction by an actual narrow nonnegative spatial-only half bump, as in 0912, including inverse positive half-only scalars and bump integrals in the coefficients. At this finite cutoff the finite Gram then remains positive by continuity. Its strictness implies these ordinary observables remain linearly independent in the reflected form. This is an existence claim on \(9m\) ordinary observables per finite cutoff; it does not claim a cutoff-uniform bump radius, positivity for all superpositions, a physical-partition-normalized defect bound, or the B02 gate on a cofinal spatial regulator.

The same dual tests, now for all \(k\ge0\), also prove injectivity of the leading feature map on the entire \(L^2(I;\mathbb C^9)\): vanishing image kills every polynomial moment of each boundedly matched \(h_{jr}\), and polynomials are dense in \(L^2(I)\). Thus any fixed finite-dimensional \(L^2\) amplitude space, not necessarily polynomial, has a strict leading gap and is eventually positive uniformly in even AP \(T\). This does not give eventual uniform sign of the whole infinite-dimensional operator: the feature Gram is compact, since its continuous kernel is square integrable on \(I^2\). For quantitative growing dimension use the polynomial construction above.

Replay: 1,104 exact Legendre orthogonality, monomial moment, coefficient-bound and endpoint checks in the companion script. The replay only verifies the moment algebra.
