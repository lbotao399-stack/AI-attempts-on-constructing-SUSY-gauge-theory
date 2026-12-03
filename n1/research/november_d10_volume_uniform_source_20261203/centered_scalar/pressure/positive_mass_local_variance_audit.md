# A compact physical scalar loop has diverging gauge variance at a fixed positive bare mass

Independent proof audit and local extension by the OpenAI Codex research agent review for Renko6626, Issue 301. The main author supplied the Casimir integration-by-parts argument for the global scalar. The extension below applies to each of two prescribed compact scalar smears. At a strictly positive bare mass the original oriented Pfaffian is positive, so the finite probability in the proof is exactly its signed vacuum normalization.

Fix a closed mass interval \(J\subset(0,1/2592]\), \(3\mid N\), cubic side \(N\), \(\beta=4\log N\), original periodic space and antiperiodic time. Write \(w=p_m\exp(-\beta E)\), where \(p_m\) is the original Majorana Pfaffian, \(E\) the Wilson plaquette energy, and \(\nu\) the probability proportional to \(w\) relative to product Haar measure. Put \(x=1+m\). The gauge observable for one logarithmic site-mass derivative is

\[
s_z=\tfrac{x}{2}\operatorname{Re}\operatorname{tr}_{12}(D_m^{-1})_{zz}.
\]

The physical lattice source is \(F_z=a b(az_0)\varphi(a\mathbf z)\), with real smooth compact \(b,\varphi\), and \(S_F=\sum_z F_zs_z\). On any fixed physical torus containing these supports, for any nonzero such test and all sufficiently small \(a=\ell/N\),

\[
\operatorname{Var}_{\nu}(S_F)\ \ge\
\frac{c_J}{(1+\beta)^2}\sum_zF_z^2,\qquad
\lim_{a\to0}a^2\sum_zF_z^2
=\int b^2\,dt\int \varphi^2\,d^3y .
\]

In particular the lower bound diverges at least as \(a^{-2}(1+\beta)^{-2}\). Each spatial or temporal mean may vanish.

## Finite integration by parts

For each positively oriented temporal edge \(e_y\) issuing from \(y\), let \(\Delta_e=\sum_{j=1}^3 X_{e,j}^2\), where \(X_{e,j}\) differentiates left multiplication by \(\exp(-it\sigma_j)\). Set \(B_e=(\Delta_e w)/w\). Haar integration twice gives

\[
\mathbb E_\nu B_e=0,\qquad
\mathbb E_\nu(s_zB_e)=\mathbb E_\nu\Delta_e s_z,\qquad
\mathbb E_\nu(B_f B_e)=\mathbb E_\nu\Delta_e B_f .
\]

All functions are smooth at finite positive \(m\). In the AP mesh a translation of the seam is accompanied by the spinor rephasing. These gauge observables and derivatives preserve translation invariance. Consequently \(k(u)=\mathbb E_\nu\Delta_{e_y}s_{y+u}\) is independent of \(y\).

Uniformly on \(J\), the inverse hop series has ratio \(r\le 4/(4+\inf J)<1\). Its block between sites \(z,z'\) has norm at most \((\inf J)^{-1}r^{\operatorname{dist}(z,z')}\). Link derivatives of \(D_m\) of any fixed order are bounded and supported at the two endpoints. Applying the inverse derivative formula twice at one edge gives \(|k(u)|\le C_J e^{-c_J\operatorname{dist}(0,u)}\). For the derivatives of \(\log p_m\) up to total order four involving two edges \(e,f\), a derivative-trace term has at least one propagator between the two edge supports if these are disjoint. Its finite rank at an edge bounds the trace without any ambient-volume factor. The result is \(C_Je^{-c_J\operatorname{dist}(e,f)}\), and all single-edge derivatives in question are uniformly bounded. The Wilson plaquette action has bounded local derivatives supported on individual plaquettes.

Now expand
\[
\Delta_e B_f=\Delta_e\Delta_f\log w+
   \sum_{j=1}^3\Delta_e\big(X_{f,j}\log w\big)^2 .
\]
Leibniz's rule yields terms with one mixed derivative, possibly multiplied by a first derivative, or two mixed derivatives. This remains valid with derivatives in their displayed order at a repeated edge. Thus
\[
|\mathbb E_\nu B_eB_f|
 \le C_J(1+\beta)^2e^{-c_J\operatorname{dist}(e,f)}.
\]
It follows by the torus convolution bound that \(B_F=\sum_yF_yB_{e_y}\) satisfies \(\operatorname{Var}B_F\le C_J(1+\beta)^2\sum_y F_y^2\).

## The nonzero local response

Summing \(k(u)\) gives \(\mathbb E_\nu\Delta_e\partial_\tau\log p_m\), where \(\tau=\log x\). This local derivative of the full log Pfaffian can be uniformly approximated by a fixed-radius gauge-invariant hop expansion. Indeed, cyclically anchor each trace at a differentiated edge. Near order \(n\) its uniform bound has the form \(C_J n^Cr^n\), with finite anchor rank. Cut off this series and then take \(N\) large enough that the underlying patch does not wrap or else move the spin seam outside the patch. The actual positive-sea mean plaquette energy is \(O_J(V/\beta)\), uniformly on \(J\). Translation in each orientation and nonnegativity give mean \(O_J(1/\beta)\) per face. On each fixed contractible patch the plaquette holonomies therefore tend to identity in probability. A tree gauge expresses the links there in terms of finitely many such holonomies. The summed link Casimir of the truncated scalar is gauge invariant, so this finite continuous function tends to its flat value in expectation. Uniformity in \(m\) follows from the uniform exponential expansion and uniform continuity of each finite truncation. [Positive-sea estimates and single-link coefficient](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/754083e61b016004fcf2ecfa3fafdd1ecddb4b28/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pressure_curvature_coefficient.md#L13-L63)

With the Pauli generator normalization above the infinite-lattice flat value of \(\Delta_e\log p\) is \(48h(1+h)\), the sum over three colors of \((32h+32h^2)/2\). We use temporal edges throughout. The native temporal AP and spatial periodic meshes converge to the same infinite-lattice integral as \(N\to\infty\) at this positive gap. For \(B=1+m+\sum_{i=1}^3(1-\cos p_i)\), \(s^2=\sum_i\sin^2p_i\), \(t=B^2+s^2-1\), and \(D=t^2+4s^2\), the normalized Brillouin integral gives
\[
1+2h=\int t/\sqrt D>0,\qquad h'=4\int B s^2/D^{3/2}>0 .
\]
Here \(B\ge1+m>1\). Differentiating the uniformly gapped flat formula gives \(48x h'(1+2h)>0\) uniformly below on the compact interval \(J\). Hence for all large admitted \(N\), \(\sum_u k(u)\ge c_J>0\).

For any real lattice test use the exact identity
\[
\operatorname{Cov}(S_F,B_F)
=\sum_uk(u)\langle F,\tau_uF\rangle
=\Big(\sum_uk(u)\Big)\|F\|_2^2-\tfrac12\sum_u k(u)\|\tau_uF-F\|_2^2 .
\]
On a shortest torus path, \(\|\tau_uF-F\|_2^2\le\operatorname{dist}(u,0)^2\sum_\mu\|\nabla_\mu F\|_2^2\). The exponential second moment of \(k\) is uniformly finite. For the sampled smooth physical \(F\), the last Dirichlet sum divided by \(\|F\|_2^2\) is \(O_F(a^2)\) by smoothness and Riemann summation. Thus \(\operatorname{Cov}(S_F,B_F)\ge\frac12c_J\|F\|_2^2\) eventually. Cauchy–Schwarz and the upper bound for \(\operatorname{Var}B_F\) prove the claim.

## Scope at distinct times

For two nonzero tests \(F,G\) in disjoint compact physical time intervals, both self-variances diverge by the preceding estimate. Their product Cauchy–Schwarz upper bound cannot stay finite. This leaves their actual cross-covariance open. Indeed the same local kernels imply \(|\operatorname{Cov}(S_F,B_G)|\le C_J e^{-c_J s/a}\|F\|_2\|G\|_2\) when the shorter cyclic support gap is \(s>0\). The analogous \(B_F,B_G\) bound has the additional factor \((1+\beta)^2\). This demonstrates why a diagonal fluctuation floor is compatible with a finite disjoint-time limit.

All arguments use a compact positive **bare** mass interval. They establish no bound on a prescribed negative or massless Ward trajectory. The contribution at coincident times and all other terms of the physical source derivative are kept separate in stating what the loop variance measures. The previously proved mass-integrated \(o(1/\beta)\) two-loop variance per site is compatible with this pointwise lower bound of order \(\beta^{-2}\). [Same-sea integrated variance](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/754083e61b016004fcf2ecfa3fafdd1ecddb4b28/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pressure_curvature_coefficient.md#L77-L103)

An independent exact symbolic calculation verified the derivative formula for \(h'\). Finite rational fixtures on tori of lengths 5, 8 and 11 verified the signed-kernel correlation identity and the shortest-path difference estimate. The analytic proof gives all volume and cutoff constants.
