# The actual spatially summed current and its local marked mass response

Use the full original signed AP Wilson--Majorana trace at any vanishing sequence of real bare masses in the cap, in particular near-pole \(m_N=-b_N/\beta_N\) with bounded \(b_N\). The trace denominator is the actual \(Z_N\), Gauss projection is unchanged, and \(t=N/3\). The original cross-current uses a zero spatial momentum source, not a point probe with an uncontrolled spatial triangle inequality. We keep the conventional normalization \(N^{-3/2}\) at each spatial summation, so their paired norm is exactly the usual \(N^{-3}\) normalized product.

Inputs: the actual two-step clover transfer and force decomposition in the Ward packet dressed_thermal_mark_bound.md, and the true signed [electric Casimir moment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_casimir_tail.md) and [physical spatial plaquette first moment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_plaquette_coefficient.md). The novelty is an absolute bound for the full spatial sums, and a separate marked derivative comparison which removes the extensive coincident mass factor. It does not bound the remaining connected mass derivative of the propagating histories.

## 1. The spatial electric derivatives have a no-volume CAR bound

Use the exact local temporal gauge and coherent pin representation of the original clover. For each fixed orientation, temporal placement and spin component, the kinetic part of its spatially summed mark is an unmarked-transfer factor times
\[
 B=V_s^{-1/2}\sum_{e,a} D_e^a H_{x(e)}^a,\qquad V_s=N^3,
\]
in either order, with the original signs included. Here \(D_e^a\) is the indicated left or right Haar derivative based at vertex \(x(e)\) and \(H_{x(e)}^a\) is the original constant-coordinate linear CAR pin. Both temporal orientations of the physical clover are among a fixed finite number of such groups. The scalar prefactor of each bare electric leaf is \(O(1/\beta)\). A derivate acting on the opposite endpoint is not set equal to this matching form: the exact residual is the canonical force contact treated below.

Split any linear mixture into annihilator and creator parts. In the annihilator case, write \(B=V_s^{-1/2}\sum_i A_i c_i\), where i includes exact site, spin and color, and \(A_i\) is a fixed finite linear combination of gauge generators on incident edges. They commute with all CAR factors. On the smooth finite-charge core, the exact adjoint algebra gives
\[
 V_s(B^\dagger B+BB^\dagger)
      =\sum_i A_i A_i^\dagger+
           \sum_{i,j}c_i^\dagger[A_i^\dagger,A_j]c_j.
\]
The first term is at most \(C\sum_e C_e\) as a form by bounded incidence and Cauchy--Schwarz. Distinct link generators commute, and left/right generators of the same link commute. Thus the second term contains only boundedly many terms per e, each a single derivative on that link times two bounded CAR factors at its endpoints with fixed color structure constants. On the same core each such absolute quadratic form is at most \(C(\|D_e^a\psi\|^2+\|\psi\|^2)\) by Cauchy--Schwarz. Taking the creator case by adjoint and finite spin sums gives the true form estimate
\[
 B^\dagger B,\ BB^\dagger\ \preceq\ C V_s^{-1}\sum_e(1+C_e)
\]
after compression to the unchanged physical space. No gauge moment of order higher than one is needed here. Because \(\omega_{\rm kin}(C_e)\le C\beta\) in the actual signed thermal state, both thermal squares of the bare electric kinetic part are \(O(\beta^{-1})\) with no spatial-volume loss.

## 2. The actual canonical force adjoints are quasilocal odd sums

Take the original triangular multiplication factor \(L=\sqrt v\,e^R M_b^{1/2}\), so \(LL^\dagger=A=vF\). Here \(M_b=\det b\,\Gamma_{\rm Fock}(b^{-1})\), \(R\) is the actual pure-annihilator pair generator, \(b\in[\alpha,b_{\max}]\), \(\partial_m b=I\), and \(\partial_m R=0\). This is simply a relative spatial frame, not a new representation of the gauge weight. At a based link e write
\[
 J_e=L^{-1}(D_e A)L^{-\dagger}=\Omega_e+\Omega_e^\dagger,
 \qquad \Omega_e=L^{-1}D_e L .
\]
The force contact in opposing electric leaf placements is exactly \(J_e\) on the appropriate side of the corresponding relative linear pin. Its scalar part is \((D_e\log v)I\) plus the derivative of the finite-rank fermion determinant prefactor. The true spatial plaquette mean gives \(\omega(|D_e\log v|^2)\le C\beta\). The normalized spatial sum of this gauge scalar times a linear pin is a single CAR linear operator, with pointwise squared coefficient norm bounded by \(CV_s^{-1}\sum_e |D_e\log v|^2\): the pin conjugation is a common uniformly bounded linear map on coefficients, and the spatial incidence is bounded. Hence its original physical thermal squares after the bare clover factor are \(O(\beta^{-1})\).

For the remaining fermionic contact the one-particle derivatives \(D_e b,D_e A_{\rm can}\) are supported on the two endpoints and have uniformly bounded rank and trace norm. All \(b^s\) for \(s\in\{-1,-1/2,1/2\}\) are exponentially local uniformly: approximate the analytic scalar function uniformly on the fixed spectral interval by polynomials of degree r with error \(Ce^{-cr}\), and use the original nearest-neighbor range. Their local gauge derivatives are trace-class and exponentially localized at e. For example \(D_eb^{-1/2}\) is the integral of \(-(b+u)^{-1}(D_e b)(b+u)^{-1}u^{-1/2}/\pi\). The uniform local trace-norm bound and its spatial tail follow by truncating the two resolvents around the endpoint support; the resolvent analytic-polynomial bound has fixed exponential rate and prefactor \(C/(\alpha+u)\), integrable with the displayed weight. The analogous first powers can be obtained by multiplication by \(b\). Scalars such as \(\operatorname{Tr}b^{-1}D_eb\) have uniformly bounded norm and do not affect CAR support.

In \(\Omega_e\), the nonscalar ordinary Fock piece is a one-body differential \(d\Gamma(b^{1/2}D_eb^{-1/2})\) and the pure pair derivative is \(D_eR\) conjugated by \(M_b^{1/2}\). The latter identity uses the commutation of even pure-annihilator quadratics before taking the derivative. Trace-norm locality of these matrices controls Fock operator norms via the CAR fact that the one-body and pairing norms are bounded by their one-particle trace norms (up to fixed constants in pair convention). The relative linear spin pin also has uniformly local approximants, since its coefficients are obtained by applying \(b^{\pm1/2}\) and the original bounded range pair matrix. Consequently the product of the nonscalar fermionic force contact with its pin is an odd operator \(O_e\) with an odd approximant supported in an r-neighborhood of the edge endpoints and norm error \(Ce^{-cr}\), uniformly in the gauge field. The same holds for its opposite ordering and adjoint. Disjoint odd CAR polynomials anticommute, so
\[
 \|\{O_e^\dagger,O_{e'}\}\|\le Ce^{-c\,\mathrm{dist}(e,e')}.
\]
Summing the anticommutator before taking the norm shows \(\|V_s^{-1/2}\sum_e O_e\|\le C\). The bound is pointwise in spatial gauge coordinates. The scalar factor \(D_e\log v\), measured separately above, was not included in this claimed bounded norm.

These relative spatial bounds transport through the exact polar isometries of the canonical transfer, not by differentiating any inverse of kinetic \(K\). The triangular-to-spatial unitary is fiberwise, so it preserves gauge scalar norm bounds; the common spatial-to-kinetic polar intertwines the original two thermal trace powers. For an unbounded derivative term and for the bounded relative terms alike, the true thermal estimate after moving the actual adjacent powers is
\[
 Z_N^{-1}\|T^{(N-u)/2}Y T^{u/2}\|_2^2
 \le (1-u/N)\omega(YY^\dagger)+(u/N)\omega(Y^\dagger Y)
\]
in the indicated operator frame, by termwise weighted arithmetic-geometric mean and nonnegative spectral squares (or bounded truncation). The small shift of u due to the grouped leaf is taken as it occurs in the original mark; both powers still sum to N. Thus the original complete normalized electric spatial sum has reflected square \(O(\beta^{-1})\) at the admitted disjoint lags, retaining both arcs and the force contact. The full magnetic spatial sum has the same bound since its combined linear coefficient has squared norm \(CV_s^{-1}\sum_{x,P}(1-q_P)\), and the actual physical spatial mean is \(O(\beta^{-1})\). The ordinary full current and separately the original electric current therefore have
\[
 G_X(u),G_E(u)\le C/\beta
\]
at the true signed normalization for macroscopic admitted lag u and its finitely many shifts. This is an **absolute upper** estimate, not a lower on \(G_X(t)\) or a comparison \(G_E/G_X\). In particular it replaces polynomial upper prefactors by \(O(\beta^{-1})\) in the all-rows Ward high-band estimate, using its earlier true lags and both signs of the thermal gap.

## 3. Massive derivative of the actual coincident force coefficient

At each spatial field, uniform bare mass gives \(\dot L=L H_0/2\) exactly, where
\(H_0=\operatorname{Tr} b^{-1}-d\Gamma(b^{-1})\).
This follows by differentiating the positive square root of \(M_b\) in its fixed one-particle spectral frame, since the uniform variation is the identity. The conjoined undressed pin uses the actual coherent matrix \(M=H_L A H_R\), with the original CAR order, not a product of independent coherent insertions. In triangular variables
\[
 X=L^{-1}M L^{-\dagger}=\mathcal L\mathcal R,\quad
 \mathcal L=L^{-1}H_L L,\quad
 \mathcal R=L^\dagger H_R L^{-\dagger}.
\]
Here H_L and H_R are held at their literal fixed bare coefficients. Direct differentiation gives
\[
 L^{-1}\dot M L^{-\dagger}-\tfrac12\{H_0,X\}
 =\dot X=\tfrac12\big([\mathcal L,H_0]\mathcal R+
                                   \mathcal L[H_0,\mathcal R]\big).
\]
Every linear CAR conjugate remains linear and uniformly bounded; its commutator with the nonscalar \(d\Gamma(b^{-1})\) is another linear form with coefficients multiplied by the uniformly bounded \(b^{-1}\). The scalar trace commutes exactly. For a fixed ordered product the same follows from the Leibniz rule, preserving all source ordering. This identifies a *local explicit correction* and a *symmetric extensive insertion associated with the scalar mass (a non-scalar operator on Fock space)* at the very same slot. Only the local correction has been bounded strongly; the extensive one has not disappeared.

For the electric force coefficient, differentiate before taking any polar. The exact mixed relative derivative is
\[
 \dot\Omega_e=\tfrac12[\Omega_e,H_0]+\tfrac12D_eH_0,qquad
 \dot J_e=D_eH_0+\tfrac12[\Omega_e-\Omega_e^\dagger,H_0].
\]
The first term is the one-body hole differential of \(-b^{-1}(D_e b)b^{-1}\), of uniformly bounded trace norm and exponential localization. The commutator also has that locality and size: for the one-body part use \([d\Gamma(B),d\Gamma(C)]=d\Gamma([B,C])\), and for a pair use the corresponding CAR relation giving a single-particle anticommuted matrix with the bounded \(b^{-1}\). Scalar vacuum trace and scalar spatial gauge force drop out of this particular derivative. In raw mass differentiation of \(D_e A\) the term \(\{H_0,J_e\}/2\) still accompanies this explicit local correction. In the forced pin there are also terms from the mass derivative of its linear coefficient, e.g. \(J_e\dot X\), which can contain \(D_e\log v\); these carry the original force thermal scale, **not** the stronger bound below.

The bare operator for the sum of the \(\dot J_e\)-coefficient corrections times its actual linear pins consequently has norm \(O(\beta^{-1})\), by the pointwise quasilocal odd anticommutator estimate of §2 and the exact original electric prefactor. This is a genuine gain over the ordinary \(\beta^{-1/2}\) rms of the electric source. On the true two-history Ward derivative all pairings with this one explicit corrected mark may now be bounded from the real physical reflected source norms. After restricting only the external complete transition labels at the base mass to \(|\xi|\le \Lambda\), centered shifts insert \(\sinh\xi\) (or the generator \(\xi\) if chosen). Thus, uniformly in the original signed cap along the stated sequences,
\[
 \begin{split}
 |\dot c_i^{(\dot J)}| &\le (C/\beta)\sqrt{G_X(t;\mathrm{low})},\\
 |\dot d_i^{(\dot J)}| &\le (C\sinh\Lambda/\beta)\sqrt{G_X(t;\mathrm{low})},\\
 |\dot\tau_i^{(\dot J)}| &\le (C\sinh\Lambda/\beta)
       \left[\sqrt{G_X(t;\mathrm{low})}+\sqrt{G_E(t;\mathrm{low})}\right].
 \end{split}
\]
Here the low restriction is at the **fixed derivative base mass**; it is not differentiated as a moving projection. These bounds follow by spectral Cauchy--Schwarz, keeping the actual current in the other mark and using the spatially normalized operator bound on the corrected mark. The source geometry is shifted with the whole corrected mark, so the external energy multiplier applies without introducing an extra derivative on an internal slot. They apply to the sum of corrections at either marked endpoint, since there are a fixed number of placements.

In particular, using §2 and the true unchanged low \(d,\tau\) of size \(O(\sinh\Lambda/\beta)\), the contribution of this explicit force-coefficient part to the **physical normalized signed numerator slope** satisfies
\[
 |\partial_m p|_{\dot J,\mathrm{explicit,low}}
       \le C\,\sinh^2\!\Lambda\,\beta^{-5/2}.
\]
The products are formed from separate original normalized histories after bounding their corresponding marks. The analogous explicit Wronskian error is bounded by \(C\sinh\Lambda\,\beta^{-5/2}\). Both are absolute estimates. They do not permit division by an unproved lower bound on the actual \(W\), do not establish an endpoint sign, and do not control the large connected derivative from the extensive propagated scalar-mass insertions. A mass-independent choice of source coefficients in the bare action does not set these *relative frame correction terms* to zero; the displayed decomposition is exact for the literal original marked variation and its scalar piece together.
