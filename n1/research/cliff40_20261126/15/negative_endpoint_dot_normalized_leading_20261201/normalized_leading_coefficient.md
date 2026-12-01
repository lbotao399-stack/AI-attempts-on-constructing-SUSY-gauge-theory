# Link-local pure-gauge normalization of the original highest Ward coefficient

Dot, independent direct Ward lane. This strengthens the finite coefficient input, not the negative endpoint or tuning criterion. Keep the original pure Wilson gauge marginal that occurs in the **highest bare-mass coefficient** of the original complete Wilson–Majorana numerator. Do not replace the original finite-mass Pfaffian or its signed partition by this pure-gauge law.

## 1. Input, exact marks and statement

Use the [inherited highest coefficient identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/sources/full_ward_numerator_calibration.md), equations (3), (10)–(13): for \(t=N/3\), \(u=t-1\), \(3\mid N\), \(N\ge36\), and \(\beta\ge4\),
\[
[m^{12N^4-2t}]P=-2B(u)E(u).
\]
Every gauge factor, color and clover leaf in \(B,E\) is the inherited coefficient. Both integrations in their product are independent. The [inherited complete pure-gauge transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/absolute_original_determinant_anchor.md), equations (14)–(20), uses \(T=MKM\), \(M=v^{1/2}\), where \(v\) is the complete spatial Wilson density and \(K\) the complete temporal convolution. The neutral and adjoint physical sectors are distinct; the gauge-projected thermal trace \(Z_g=\operatorname{Tr}_0(T_0^N)\) is precisely the original normalized-Haar pure-gauge partition. In particular the seam holonomy in its kernel identity is integrated, not set to identity.

Use a single complete magnetic plane \(F=F_{12}\) or electric direction \(D=D_1\), both three-color outputs. The two exact inherited marks factor:
\[
  J_B=T_{\rm adj} F T_0,\qquad
  J_E=(2/\beta)T_{\rm adj} D T_0.
  \tag{1}
\]
For the first identity, \(F\) commutes with \(M\); for the second, \(2M D M=\{D,v\}\) as an ordered operator, retaining the complete density derivative. On vector adjoint/neutral spaces let \(O\) denote \(F\) or \(D\). The positive spectral moments of the same original thermal law are
\[
  M_j[O]=\frac1{Z_g}\sum_{r,s}\lambda_s^{N}
    (\lambda_r/\lambda_s)^j|\langle r,O s\rangle|^2 .
  \tag{2}
\]
Here \(r\) is adjoint, \(s\) neutral; all their states, momenta and splittings are those of the complete physical gauge sectors. From (1) and the inherited reflected trace there is \(B(u)/Z_g\ge M_u[F]\) and \(-E(u)/Z_g\ge(4/\beta^2)M_u[D]\). Only these lower estimates select a plane: the exact \(B,E\) still retain all planes.

Define
\[
\begin{aligned}
 h&=2^{-24},\quad
 H=1+\tfrac34(\beta^2+\beta),\quad
 C_{\rm loc}=16^4[(1+\beta)H]^4,\\
 L_B&=\tfrac1{16}h^{16}e^{-192\beta},\qquad
 L_E=\tfrac{\beta^2}{4}h^{26}e^{-312\beta},\\
 U_B&=4 C_{\rm loc},\qquad U_E=8H+8\beta^2 C_{\rm loc}.
\end{aligned}
\]
Then the fully integrated coefficient obeys
\[
 \boxed{\frac{[m^{12N^4-2t}]P}{Z_g^2}
 \ge \frac8{\beta^2}\frac{(L_B L_E)^{u+1}}{(U_B U_E)^u}>0.} \tag{3}
\]
In particular at \(\beta_N=4\log N\) its normalized lower bound has log cost \(O(N\log N)\), rather than a bulk \(\beta_NN^4\) action penalty. The same method gives \([m^{12N^4-2t-1}]\widehat\delta/Z_g^2\ge (16/\beta^2) L_B^{t+1}L_E^t/(U_B^t U_E^{t-1})\) using the inherited \(-4B(t)E(t-1)\) identity. These are not finite-mass bounds.

## 2. Link-local positive anchors at \(j=0\)

Let \(\rho(U)=\sum_s(\lambda_s^N/Z_g)|f_s(U)|^2\) on the spatial link variables, with \(f_s\) the neutral eigenfunctions. It is the positive pure-gauge marginal at one slice. In the temporal gauge trace, before integrating the last gauge transformation, the diagonal kernel is the product of all spatial Wilson factors and all temporal convolution factors. Thus \(\rho=v\mathcal F\) with \(\mathcal F>0\), and for any one color component of a based derivative \(D=D_1\), the two kernels adjacent to that slice imply
\[
 |D^a\log \mathcal F|\le2\beta .
 \tag{4}
\]
Indeed each of two adjacent kernels has at most two affected link terms, with each logarithmic derivative at most \(\beta/2\). A gauge transform of the differentiated endpoint rotates its generator without changing this bound. The remaining kernel factors and holonomy integrations are positive, so (4) survives the integral and normalization. Derivatives of the eigenfunction diagonal sum exist and may be taken termwise: the \(T^N=T T^{N-2}T\) representation bounds the summed ordinary and derivative squares by the corresponding ordinary and derivative \(L^2\) norms of the smooth endpoint kernel, uniformly on the compact slice.

For any chart fixing \(s\) spatial links at that slice within operator distance \(1/64\) of selected centers, its conditional probability at fixed **all** outside link variables and final holonomy is at least \(h^s e^{-12\beta s}\). Every selected link occurs in exactly four spatial and two temporal plaquettes (or kinetic factors); each affected Boltzmann factor lies in \([e^{-2\beta},1]\). The rest cancels in the conditional ratio. The Haar ball lower bound follows by writing \(U=\cos\alpha I-i\sin\alpha\,n\cdot\sigma\). Its operator distance to identity is \(2\sin(\alpha/2)\). The Haar subinterval \(\alpha\in[1/128,1/64]\) has probability at least \(h\) from density \(2\sin^2\alpha/\pi\), using \(\sin\alpha\ge2\alpha/\pi\) and \(\pi<4\). Haar translation gives the same for every center. Integrating the conditional estimate gives the same chart probability under \(\rho\).

For the magnetic chart choose one opposite edge that occurs in just one of the four clover leaves and set it to \(\exp(\pi T_a)\), all remaining clover edges to identity. The norm of the complete clover is \(1/2\) at that reference point in the inherited quaternion normalization. Varying all at most sixteen edges by at most \(1/64\) changes each quaternion vector of a plaquette by at most \(4/64\), by telescoping four unitary matrices. Hence the full clover still has norm at least \(1/4\), and \(M_0[F]=\int \rho\,|F|^2\ge L_B\).

For the electric direction fix the outgoing and incoming direction-1 links at identity, and include the other edges of all eight incident spatial plaquettes, using at most \(2+3\cdot8=26\) links. None of these plaquettes contains both target links; their opposite direction-1 links are mutually distinct. Choose all transverse links equal to identity. Orient each trace with target forward. For a positively varied target, choose the opposite link \(\exp(\pi T_a)\). The derivative of its half trace is exactly \(+1/2\) because \(\partial_\xi \cos[(\xi-\pi)/2]_{\xi=0}=1/2\). If the incoming based derivative convention uses a negative sign, choose \(\exp(-\pi T_a)\) for its four opposite links instead. This yields eight aligned \(+1/2\) derivatives under the two ordered contributions to \(D_1^a\). As each trace derivative inserts one unitary-normalized generator of norm \(1/2\), its deviation on the full chart is at most \(2/64\). Therefore \(D_1^a\log v\ge(15/4)\beta\), and by (4) \(D_1^a\log\rho\ge\beta\). Eigenfunction Cauchy–Schwarz gives pointwise
\[
 \rho\, |D_1^a\log\rho|^2
 \le4\sum_s(\lambda_s^N/Z_g)|D_1^a f_s|^2 .
\]
Integrate over the stated chart and retain all three derivative rows in the full norm to get \(M_0[D]\ge L_E\). The chart lower bound is uniform in the entire exterior, rather than a near-identity constraint on every link in the volume.

## 3. Link-local inverse moment with the same physical trace

Write \(A=K^{1/2}M=\mathcal U T^{1/2}\) in the neutral and adjoint spaces, with unitary polar factor on each. Both factors are injective with dense range. The kinetic-centered conjugate of \(T\) is \(\widetilde T=AA^\dagger=K^{1/2}vK^{1/2}\). Using \(T^{1/2}=M K^{1/2}\mathcal U\), both sides of an inverse half-power identity can be checked first on their range:
\[
 T_{\rm adj}^{-1/2} O T_0^{1/2} =
 \mathcal U_{\rm adj}^{\dagger}\,
 K_{\rm adj}^{-1/2}(M^{-1} O M)K_0^{1/2}\,\mathcal U_0.
 \tag{5}
\]
For \(O=F\), the middle source is \(F\); for \(O=D\) it is \(D+(D\log M)\). Identity (5) means the bounded weighted extension described next, not an inverse acting on an unrestricted state. The unbounded derivative and inverse moments below are integrable in the exact Gibbs trace.

For a multiplier \(f\) with fundamental degree one on each of \(s\le4\) active links, and no dependence on other links, write \(C_e=-\sum_a (X_e^a)^2\) for the invariant one-link Casimir. Peter–Weyl dimension index \(\ell_e+1\) gives \(C_e=\ell_e(\ell_e+2)/4\). Multiplication by one fundamental link matrix element or its inverse shifts \(\ell_e\) only to \(\ell_e\pm1\), by the two-dimensional \(SU(2)\) tensor rule. The one-link convolution eigenvalues are \(2 e^{-\beta}I_{\ell+1}(\beta)/\beta\). Positivity of the Bessel series gives \(I_{\nu+1}/I_\nu\le\beta/[2(\nu+1)]\), and the same series gives \(I_\nu-I_{\nu+2}=2(\nu+1)I_{\nu+1}/\beta\). For either shift from \(\ell\) to \(\ell'\) the ratio \(\lambda_\ell/\lambda_{\ell'}\) is at most \((1+\beta)(\ell+2)\). Spectator eigenvalues of \(K\) cancel exactly. The at most \(2^s\) outgoing and incoming labels per active representation tuple, by Cauchy–Schwarz and orthogonality of different output tuples, give
\[
 \|K^{-1/2} f K^{1/2}w\|^2\le
 4^s\|f\|_\infty^2 (1+\beta)^s
 \left\langle w,\prod_{e\ {\rm active}}(\ell_e+2)w\right\rangle .
\]
This holds on full kinematic spaces, then on the indicated physical domain and range for a gauge-covariant sum. It applies to vector-valued multipliers with the full color norm. Within each local sector use \(\ell+2\le4(1+C_e)\).

The normalized physical expectation of \(\prod_e(1+C_e)\) under \(\widetilde T_0^N\) is at most \(H^s\). Indeed move the commuting powers of \(K\) cyclically so the local Casimirs act on one complete temporal kernel \(K\) only. The projection onto gauge-invariant functions reinstates the exact final holonomy and commutes with each Casimir. On a single Wilson convolution factor, the logarithmic first and second derivatives are bounded by \(\beta/2,\beta/4\), respectively, so taking the three Casimir generators and the absolute value gives \(|(1+C_e)K|\le H K\). Different links differentiate their exact respective factors, so multiplying the bounds keeps all other Wilson weights. The resulting positive trace is precisely \(Z_g\), not an unrestricted trace. The cyclic identities are legitimate for finite \(N\) by smoothing of \(K\) (or from its convergent Peter–Weyl series with the inserted finite-order derivatives).

For \(F\) there are four leaf multipliers, each with vector norm at most \(1/2\), on four links, giving \(M_{-1}[F]\le4C_{\rm loc}\). For \(D\), the original local left/right derivative commutes with the full central \(K\), and its total squared norm is bounded by \(2(C_{e_{\rm out}}+C_{e_{\rm in}})\) in quadratic form. The Gibbs trace bound for this term is \(4H\). The other part \(D\log M=(1/2)D\log v\) is the sum of eight differentiated spatial half-trace multipliers, each of vector norm at most \(\beta/4\), each on four links. Its Gibbs bound after conjugation is \(4\beta^2 C_{\rm loc}\). Squaring the sum of the two complete parts costs factor two and yields \(M_{-1}[D]\le U_E\).

For precision on the domains in (5), every \(f_s\) has finite derivative norm from the smooth kernel. Decompose \(\mathcal U_0 f_s=\lambda_s^{-1/2}K^{1/2}M f_s\); the \(K\)-smoothed vector lies in all local Casimir form domains, so the multiplier estimate by Peter–Weyl limits is applicable, including its claimed range under \(K^{-1/2}\). Applying the inverse half power in the spectral sum has no absolute-volume factor; equality of (5) follows by applying the bounded \(T_{\rm adj}^{1/2}\) to the stated right side. Summing its squared norm with \(\lambda_s^{N}/Z_g\) is exactly \(M_{-1}[O]\).

## 4. Propagation, non-overlap and actual remaining gate

Normalize the positive spectral weights in (2) by \(M_0[O]>0\). For \(u>0\), Jensen on \(x^{-1}\mapsto(x^{-1})^{-u}\) gives \(M_u[O]\ge M_0[O]^{u+1}/M_{-1}[O]^u\). This proves (3). Any zero in the spectrum is handled by the inherited strict injectivity: all terms have positive eigenvalues, and local negative moment finiteness was proved above. No spectral gap of the full transfer was assumed.

This proof improves the complete top coefficient at genuine gauge conditional normalization and linear \(N\) log cost. Fresh [#239 magnetic-envelope continuation, exact head 31cc8c9](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/239) concerns correlations at fixed finite mass and cannot become an input at \(m=-1/2592\) merely by translating (3). At finite mass the positive physical transfer has a full matrix-valued canonical fermion factor. Its diagonal trace and complete marked law do not inherit the pure-gauge scalar product-of-positive-kernels proof used for (4); neither the Gibbs chart probability nor the log-derivative bound can be transplanted by omitting the fermion sector or its even/cubic contacts. At the already accepted heavy positive endpoint, one can also retain the common \(Z_g^2\) in the Cauchy coefficient upper bound: the inherited auxiliary circle calculation bounds each integrand by a constant independent of the gauge field, so the Wilson integral is exactly \(Z_g\) for each history. Thus the sum of absolute lower coefficients is \(<(1536/5)24^{12N^4}Z_g^2\). Taking the smaller of our normalized leading bounds for \(P,\widehat\delta\), call it \(\ell_N>0\), both heavy signs hold at any \(m\ge1+512\,24^{12N^4}/\ell_N\). Its log cost at \(\beta_N=4\log N\) is \(O(N^4)\), not the previous \(O(N^4\log N)\); this is a tighter supplier for the **already scored** endpoint only. The new highest coefficient does not control the sign of the entire mass polynomial on the cap. It does not advance the already awarded positive endpoint score.

For context [#161](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/161) controls normalized negative-mass source balls uniformly only on the power-small mass window, not at this fixed lower endpoint; [#53](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/53) gives only a volume pressure estimate in the larger \(O(1/\beta)\) negative window, and its ordered finite-volume root uses a different time fraction/coupling. The genuine sign gate remains a signed, propagated E/B current ratio or a proved matched finite-mass residual within the original mass/coupling prescription. A small-positive-coupling diagonal at each fixed N is not a substitute for the fixed running family.
