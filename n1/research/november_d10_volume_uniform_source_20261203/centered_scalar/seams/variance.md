# The local scalar covariance and its homogeneous gauge variance

Local research for Renko6626, D10 Issue #301. OpenAI Codex. Equations (1)–(6) refer only to this note. Use the original Wilson–Majorana signed partition with periodic space, AP time, \(V=N^4\), \(3\mid N\), \(\beta=4\log N\) and \(x=1+m\). Let \(F_o(q)\) be the complete logarithmic site-mass Hessian symbol, including the logarithmic coordinate contact. Its angular-band estimate \(F_o(q)\le F_o(0)+O_M(N^{-M})\) was proved in [the four-axis comparison](seam_symbol.md).

## Matched negative and zero mass

Fix the strict angular interval \(-b/\beta\le m\le0,\ b<77/100\), within the bare cap. The following reduction holds at **each** such mass, with both insertions matched to the sea mass. Take the translation-invariant event
\[
 \mathcal G=\{W=\operatorname{Re}D_0\ge (77/100)\beta^{-1}I\}
\]
for the physical Wilson matrix and its original real seams. The union of the no-mark events for any of the allowed Neumann box tilings lies in \(\mathcal G\), by dropping interbox bonds. Since \(\mathcal G^c\) lies inside the exceptional set of a fixed tiling, all complete undivided vacuum, two-row and four-row bounds on that fixed exceptional set apply. On \(\mathcal G\) the Pfaffian has the positive large-mass orientation and
\[
  \operatorname{Re}D_m\ge H=\theta_b W+\eta_b\beta^{-1}I
\]
for fixed positive \(\theta_b,\eta_b\). Use the positive conditional gauge probability \(\mu_{\mathcal G}\) proportional to the original density restricted to this event. Its total unnormalized mass divided by \(Z_m\) is \(1+O_b(e^{-c_b\beta^2})\). Translation of an AP seam changes only its spin frame, so the event and all closed scalar readings are translation invariant. The difference between the complete connected physical Hessian entries and their good-event evaluations is \(O_b(\operatorname{poly}(\beta)e^{-c_b\beta^2})\), **including** \(z=w\). On the complement use the entire two-mark Pfaffian polynomial and the additional one-mark term for the log coordinate. Splitting the two Wick terms there can generate non-integrable quantities and is unnecessary.

On \(\mathcal G\) put \(R=D_m^{-1}\), \(J_z=x\,\operatorname{tr}_{12}R_{zz}/2\) and let \(S_{\mathcal G}(q)\) be the translation-invariant covariance symbol of \(J\) in \(\mu_{\mathcal G}\). Write
\[
  v_m=S_{\mathcal G}(0)=V^{-1}\operatorname{Var}_{\mathcal G}\Big(\sum_z J_z\Big).
\]
All good-field coefficients below are summands of the original signed reading. Let \(U_q\) multiply a site spinor by \(e^{iqz}\), \(R_q=U_q R U_q^*\). Then \(F_o(q)=K(q)+S_{\mathcal G}(q)+O_M(N^{-M})\), where
\[
  K(q)=\mathbb E_{\mathcal G}J_0
       -\frac{x^2}{2V}\mathbb E_{\mathcal G}\operatorname{ReTr}(R R_q).
\]
This is the complete one-loop second log-mass derivative including its site contact. Since \(R_q\) is unitarily conjugate to \(R\), the real trace of \((R-R_q)^2\) is twice the real trace of \(R^2-RR_q\). The resolvent identity and trace Hölder give
\[
 |K(q)-K(0)|\le\frac{x^2}{4V}\mathbb E_{\mathcal G}\|R-R_q\|_{\rm HS}^2
    \le C \widehat q^2 V^{-1}\mathbb E_{\mathcal G}\|R\|_4^4.
\]
Here \(\widehat q^2=\sum_\mu |e^{iq_\mu}-1|^2\): the four directional Wilson hops are unitary and each rotated difference costs at most \(|e^{iq_\mu}-1|\). Because \(H^{1/2}R H^{1/2}\) is a contraction, \(\|R\|_p\le\|H^{-1}\|_p\). The covariant heat walk is dominated on each diagonal by the scalar one, whose torus return density is bounded by \(C[(1+t)^{-2}+N^{-4}]\). The Laplace integral for \(H^{-4}\) gives \(V^{-1}\operatorname{Tr}H^{-4}\le C_b(\beta^2+\beta^4/N^4)\). The analogous second power gives \(V^{-1}\operatorname{Tr}H^{-2}\le C_b(1+\log\beta+\beta^2/N^4)\). Consequently, at the actual mass,
\[
 0\le S_{\mathcal G}(q)\le v_m+C_b\beta^2\widehat q^2+O_M(N^{-M}),
 \qquad
 0\le v_m\le p_o''(\tau)+C_b(1+\log\beta)+O_M(N^{-M}). \tag{1}
\]
For the second inequality use \(K(0)\ge -C_b(1+\log\beta)\): the contact has nonnegative mean by accretivity, and the remaining absolute trace is bounded by the Hilbert–Schmidt square of \(R\).

The same \(v_m\) has an explicit **bounded local representative** in the physical gauge law. Take the degree-\(j\) polynomial inverse of the prior gauge-representative theorem with \(s=c_b/\beta,\ j=\lceil\beta^3\rceil\), and let \(g_z\) be \(x/2\) times its diagonal spin-color trace. It uses at most \(2j-1\) original hops. On \(\mathcal G\) it differs from \(J_z\) by at most \(C_b\beta e^{-c_b\beta^2}\). At each site \(|J_z|\le C_b\) there by the \(H^{-1}\) heat diagonal and the \(H^{1/2}RH^{1/2}\) contraction. Truncate the real \(g_z\) to \([-M_b,M_b]\) with \(M_b>C_b+1\), giving a bounded gauge invariant observable \(g_z^b\) with the same good-event accuracy. The original signed gauge variance \(V^{-1}\operatorname{Cov}_o(\sum_z g_z^b,\sum_z g_z^b)\) differs from \(v_m\) by at most \(C_b V\operatorname{poly}(\beta)e^{-c_b\beta^2}\). The same statement holds under the positive original absolute law. Only bounded gauge readings are used in these latter variances. Polynomial errors remain negligible after the Fourier row sum or physical smearing.

Use two smooth, compact temporal smears a fixed positive distance apart and real compact spatial tests, with physical source sampled as \(f_z=a h(at)\phi(a\mathbf y)\). Then \(\|f\|_2^2=O(a^{-2})\), \(\|\nabla_{\rm lat}f\|_2^2=O(1)\). On the good event both cross-time propagator blocks are \(O_b(\beta e^{-c_b s/(a\beta)})\), by a temporal resolvent tilt. The connected two-mark reading differs from the gauge covariance by a quantity smaller than every power of \(a\) at fixed physical side \(\ell=aN\). Positivity of the good gauge covariance and (1) now bound the disjoint scalar reading. For a single \(s\le\ell_t/2\), use disjoint, normalized, nonnegative time bumps whose cyclic separations lie in \([s/4,3s/4]\). Their average dominates \(C_{\lfloor s/a\rfloor}(\phi)\) by the monotonicity of the original folded positive-transfer covariance. Thus, for a fixed \(\ell,s,\phi\),
\[
  \int e^{-sE}\,d\nu_\phi(E)
  \le C_{\lfloor s/a\rfloor}(\phi)
  \le C_{\ell,s,\phi,b}\big[a^{-2}v_m+\beta^2\big]+O_M(a^M). \tag{2}
\]
At fixed cutoff, integrating the second bound in (1) over a log-mass interval \(I_N\) in the band gives
\[
 \int_{I_N} v_m\,d\tau
 \le p_o'(\sup I_N)-p_o'(\inf I_N)
       + C_b |I_N|(1+\log\beta)+O_M(N^{-M}).
\]
The pinned finite pressure slope on \(|m|\le M_0/\beta\) differs from \((1+m)A\) by \(O_{M_0}((1+\log\beta)/\sqrt\beta)\). Hence the right-hand side is \(O_{b}((1+\log\beta)/\sqrt\beta)\). Neither the pointwise \(O(a^2)\) variance of these gauge condensates nor a uniform physical bound for their small-momentum variation has been proved. Membership of the prescribed Ward mass in the angular interval also remains open.

[Angular complete exceptional cofactors](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/754083e61b016004fcf2ecfa3fafdd1ecddb4b28/n1/research/openai_november_reproduction_20261201/majorana_elimination/all_period_clipped_normalization.md#L13-L19). [Finite range Chebyshev inverse and local scalar representative](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/even_gauge_representatives.md#L11-L39). [Mass-band true finite pressure slopes](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_integrated_sea_zeros.md#L3-L15).

## An actual positive-sea variance floor, including nonzero frequencies

Now restrict the bare sea mass to a fixed positive \(J=[m_1,m_2]\subset(0,1/2592]\). The original gauge probability has the smooth strictly positive density \(w=e^{-\beta E}p_m\) relative to product Haar, divided by its integral. Write \(X=\sum_z J_z=\partial_\tau\log p_m\), \(l=\log w\), and let \(X_{ea}\) be the three left derivatives at oriented positive-coordinate edge \(e\) in the Pauli \(-i\sigma_a\) normalization. Put \(\Delta_e=\sum_a X_{ea}^2\) and \(B_e=w^{-1}\Delta_e w=\Delta_e l+\sum_a (X_{ea}l)^2\). For every smooth gauge test \(F\), compact-group integration by parts gives
\[
 \mathbb E B_e=0,\qquad \mathbb E(F B_e)=\mathbb E\,\Delta_e F. \tag{3}
\]
In particular \(\operatorname{Cov}(B_e,B_f)=\mathbb E\Delta_eB_f\). All link derivatives of \(\log p_m=\operatorname{ReTr}\log D_m/2\) through order four that contain derivatives on both \(e,f\) are bounded by \(C_J e^{-c_J\operatorname{dist}(e,f)}\), with the analogous order-one bound on one edge. Expand the differentiated trace using \(D^{-1}\), its derivative \(-D^{-1}(\partial D)D^{-1}\), the rank-bounded edge hoppings and the uniformly exponentially decaying gapped inverse blocks. Nonzero mixed edge derivatives of the gauge action occur only for coincident or common-plaquette edges. Using the product rule in \(\Delta_e B_f\) involves the fourth derivative of \(l\), a third derivative times \(X_{fa}l=O_J(1+\beta)\), and squares of the mixed second derivatives. Therefore
\[
 |\operatorname{Cov}(B_e,B_f)|\le C_J(1+\beta)^2 e^{-c_J\operatorname{dist}(e,f)}.
 \tag{4}
\]
This is a local score identity under the interacting law; it assumes no clustering of arbitrary gauge observables.

For one coordinate direction \(\mu\), let \(e=(0,\mu)\) and \(A_\mu(z)=\mathbb E\Delta_e J_z\). Uniformly in \(m\in J\), \(|A_\mu(z)|\le C_J e^{-c_J\operatorname{dist}(e,z)}\) by the same gapped formula. Moreover
\[
 \sum_z A_\mu(z)=\mathbb E\Delta_e X\ \longrightarrow\
    48 x h'(m)[1+2h(m)]>0. \tag{5}
\]
To see convergence, truncate the positive-mass hopping series for the gauge-invariant \(\Delta_e X\) at a fixed length. Its uniform error is bounded by \(C_J e^{-c_J R}\) after the polynomial derivative costs. A rooted gauge on the fixed patch tends to the identity in probability: the positive sea has mean Wilson energy per site \(O_J(1/\beta)\), so all finitely many fundamental plaquette chords tend to zero; each off-tree link is then the product of finitely many transported plaquettes. The spin seam may be placed outside the patch. Bounded convergence at that fixed radius, followed by \(R\to\infty\), gives the flat infinite-volume value, uniformly on \(J\). The pinned one-edge flat Majorana result gives \(\Delta_e\log p_m=48h(1+h)\), since each Pauli direction costs \((32h+32h^2)/2\). Its mass derivative exists uniformly by the positive gap. In the pinned notation, \(B=1+m+\sum_i(1-\cos p_i)>1,\ s^2=\sum_i\sin^2p_i,\ A=B^2+s^2-1,\ \Delta=A^2+4s^2\). Thus
\[
 1+2h=\int A/\sqrt\Delta>0,\qquad
 h'=4\int B s^2/\Delta^{3/2}>0 .
\]
The minimum of the right-hand side of (5) on \(J\) is strictly positive.

The Fourier transform of \(A_\mu\) therefore has modulus bounded below by \(c_J>0\) throughout a fixed ball \(|q|\le\delta_J\) in lattice momentum. Indeed its Lipschitz constant is uniform by the first spatial moment of the exponential bound. For \(X(q)=\sum_z e^{-iqz}(J_z-\mathbb E J_z)\) and \(B(q)=\sum_y e^{-iqy} B_{(y,\mu)}\), (3), translation and (5) give \(|\mathbb E[X(q)\overline{B(q)}]|=V|\widehat A_\mu(q)|\). The absolute row sum in (4) gives \(\mathbb E|B(q)|^2\le C_J V(1+\beta)^2\). Consequently
\[
  S_m(q)=V^{-1}\mathbb E|X(q)|^2\ \ge c_J/\beta^2,
       \qquad |q|\le\delta_J,\quad m\in J. \tag{6}
\]
For any fixed nonzero smooth compactly supported physical spacetime test \(f_z=a f_{\rm phys}(az)\), the positive magnitude of the lattice gradient controls the high-momentum squared norm by \(C_{\delta_J}\|\nabla_{\rm lat} f\|_2^2=O(1)\). Since \(\|f\|_2^2\sim a^{-2}\|f_{\rm phys}\|_{L^2}^2\), (6) gives a genuine divergent lower bound \(c_J a^{-2}\beta^{-2}\) for its **self variance under the positive gauge measure**. This holds for tests with zero integral. The integrable upper price \(o(1/\beta)\) for the homogeneous variance cannot improve to \(O(a^2)\) across a fixed positive mass interval. Using the two raw self variances in Cauchy–Schwarz cannot give an order-one separated reading. These bounds do not assert divergence of a covariance between tests with disjoint support.

[Positive gapped expansion and actual mean plaquette energy](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a087f7ffdfee59c18368c24a160109bbba025455/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pressure_curvature_coefficient.md#L13-L21). [Flat single-edge normalization and integral for \(h\)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a087f7ffdfee59c18368c24a160109bbba025455/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pressure_curvature_coefficient.md#L50-L65). [Integrated same-sea variance theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a087f7ffdfee59c18368c24a160109bbba025455/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pressure_curvature_coefficient.md#L90-L103).

## Removing one local contribution to the positive-sea variance

For a fixed coordinate direction put \(Y_z=B_{(z,\mu)}\). In the notation of (4)–(5), \(\sum_z\operatorname{Cov}(J_z,Y_0)\ge c_J\) and \(\sum_z\operatorname{Cov}(Y_z,Y_0)\le C_J\beta^2\). Set \(\lambda=c_J/(C_J\beta^2)\), decreasing \(c_J\) if needed, and use \(J_z'=J_z-\lambda Y_z\). Its homogeneous gauge variance per site is at most \(v_m-c_J^2/(C_J\beta^2)\), with \(v_m=S_m(0)\) here. Between separated supports the difference of the two covariance kernels consists exactly of the two cross terms \(\lambda\operatorname{Cov}(J,Y)\) and the term \(\lambda^2\operatorname{Cov}(Y,Y)\); (3)–(4) give exponentially decaying bounds for all three. Thus, after any fixed polynomial spatial or physical temporal smearing at positive physical separation, the original scalar reading can be written with the replaced condensate and a superpolynomially small remainder. The score contains a uniformly exponentially localized massive fermion derivative, in addition to its Wilson action terms. All finite-cutoff formulas retain the original gauge density and explicitly account for the EOM correction. The residual separated physical variance remains open.

The leading subtraction is explicit. Write \(Y_z=\sum_\mu B_{(z,\mu)}\) for this paragraph, summing all four positively oriented coordinate edges. Let \(k_m=48x h'(1+2h)\). At flat, the Pauli-coordinate Hessian of the Wilson action \(E=\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)\) is \(\delta_{ab}L_{ef}\), where \(L=d^*d\) on oriented 1-cochains. In \(\beta^{-2}\mathbb E\Delta_e B_f\), the term \(2\sum_{ab}\mathbb E[((X_{ea}X_{fb}l)/\beta)^2]\), with the squared derivative taken **inside** the expectation, tends to \(6 L_{ef}^2\). The fourth derivative of \(l\) costs \(O_J(\beta)\); the first times third derivative term divided by \(\beta^2\) tends to zero since \(\|\nabla_f E\|\to0\) in mean and the scaled third derivatives are bounded. The squared mixed Hessian is a local frame-invariant contraction; rooted flat convergence therefore applies. Equation (4) provides an exponentially summable majorant for the row sum after division by \(\beta^2\). For \(e\) in a fixed direction \(\mu\), \(L_{ee}=6\), six other parallel neighbors give \(-1\), and every other direction contributes four transverse entries of magnitude one. The zero-momentum score covariance matrix for the four edge directions, divided by \(\beta^2\), therefore tends to a matrix with diagonal \(6(36+6)=252\) and off-diagonal \(6\cdot4=24\). In particular \(V^{-1}\beta^{-2}\operatorname{Var}\sum_zY_z\to1296\). The scalar–score covariance per site tends to \(4k_m\). The exact orthogonal-projection coefficient and recovered variance are
\[
 \lambda_*=\frac{\operatorname{Cov}(\sum_z J_z,\sum_z Y_z)}
                  {\operatorname{Var}(\sum_zY_z)}
      =\frac{k_m+o(1)}{324\beta^2},\qquad
 v_m-v_m'=\frac{k_m^2+o(1)}{81\beta^2}.
\]
The errors are uniform on compact positive \(J\), and \(v_m'\ge0\) gives \(\liminf \beta^2 v_m\ge k_m^2/81\). The mixed and pure score kernels still decay exponentially between separated supports. The explicit projection removes this certified contribution from the comparison variance without removing any finite term from the physical generating functional.

In fact the whole edge-score projection has an exponentially localized kernel. Write \(\mathsf M_{ef}=\operatorname{Cov}(B_e,B_f),\ \mathsf A_{ze}=\operatorname{Cov}(J_z,B_e)\). The entrywise limit \(\mathsf M_{ef}/\beta^2\to6L_{ef}^2\) holds in an exponentially weighted absolute row norm with any sufficiently small fixed weight exponent. Uniformity follows by truncating the sum to fixed offsets using (4), and translation invariance on the finitely many orientations gives uniform convergence there. The limiting diagonal is 216 and the unweighted off-diagonal sum is 108. With a small positive distance weight the off-diagonal sum still falls strictly below the diagonal, uniformly at large \(N\). Separate \(\mathsf M\) into its diagonal and off-diagonal terms and sum the inverse Neumann series in this weighted norm. It follows that \(\mathsf M^{-1}\) is well defined on the finite edge space with weighted row norm \(O_J(\beta^{-2})\). Since \(\mathsf A\) is also exponentially localized, the exact finite-measure orthogonal projection gives
\[
 J^{\rm res}=J-\mathsf A\mathsf M^{-1}B,\quad
 \operatorname{Cov}(J^{\rm res}_z,J^{\rm res}_w)
 =\operatorname{Cov}(J_z,J_w)-D_{zw},\quad
 D=\mathsf A\mathsf M^{-1}\mathsf A^{\mathsf T}.
\]
The recovered covariance \(D\) is positive semidefinite and \(|D_{zw}|\le C_J\beta^{-2}e^{-c_J\operatorname{dist}(z,w)}\). At zero momentum the four components of \(\widehat{\mathsf A}\) converge to \(k_m\), and the limiting direction matrix of \(\mathsf M/\beta^2\) has row sum 324. Thus \(\beta^2\widehat D(0)\to k_m^2/81\). This exact projection removes all linear edge-score contributions at every momentum and changes the disjoint physical gauge reading only by the displayed short-range term. It provides no upper bound of order \(a^2\) for the residual homogeneous variance.

An independent internal AI reviewer, OpenAI Codex `seam_audit`, checked the good-event reduction, the Schatten/heat estimate, the positive-mass single-edge sign, the Haar score identities, the mixed-derivative row estimate, the low-momentum variance floor, the 252/24/1296 incidence constants and the uniform-coefficient subtraction. The full edge-space projection is the final extension. Run `python3 -I -B check_variance.py` for exact finite trace, Pauli, Haar and incidence checks.
