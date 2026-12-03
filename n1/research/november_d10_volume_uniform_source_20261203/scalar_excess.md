# Local scalar contact in the original thermal trace

One term in the logarithmic mass Hessian admits an exact local subtraction and a volume-uniform distribution estimate. Its subtraction coefficient is measured in the original finite-volume state. On joint tests vanishing on the full spacetime diagonal the unmodified term itself obeys the estimate. We use one adjoint Wilson–Majorana fermion, periodic spatial directions and the antiperiodic temporal trace on the physical Gauss space. All gauge integrations, holonomy and occupation sectors are included.

## Disintegration of the equal-slice term

Let $x=1+m>0$. On a homogeneous slice $B=x+W_s=(x+3)I-A$, where $A$ is half the sum of the six unitary spatial covariant shifts and $\|A\|\le3$. There are six coherent spin-color modes per site. A local logarithmic mass perturbation changes $B$ to $W_s+x e^{uf}$. In hole coordinates (the complementary exterior representation), the relative second derivative of the middle Fock multiplier minus the square of its relative first derivative is
$$
 \mathrm d\Gamma((Q_f-D_f^2)^{\mathsf T}),\qquad
 Q_f=B^{-1/2}xf^2 B^{-1/2},\qquad D_f=B^{-1/2}xfB^{-1/2}.             \tag{1}
$$
This is positive for real $f$, since $Q_f-D_f^2=xB^{-1/2}f W_sB^{-1} f B^{-1/2}$. Write $E(f,g)$ for the polarization of its mean on one time slice. The general transfer decomposition allows an additional nonnegative compression term and contains the cyclic covariance of the centered first insertions. For the positive-stiffness Wilson convolution the compression term vanishes, as shown below. [PR #268, exact signed logarithmic-mass susceptibility](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md#L55-L124)

Write $T=L^*G L$ for the physical transfer at $x$ with middle multiplier $G$ and mass-independent $L$. Form the positive trace-class operator on spatial links and Fock fibers
$$
 S=G^{1/2}L T^{N_t-1}L^*G^{1/2}/Z,\qquad
 Z=\operatorname{Tr}_{\rm phys}T^{N_t},\qquad \operatorname{Tr}S=1 .   \tag{2}
$$
For $\beta>0$ restrict the transfer and all its factors to gauge-invariant sections. In this representation $L=E^\dagger v^{1/2}K_{\rm W}^{1/2}$, where $E$ is the finite Fock pairing shear, $v$ the positive spatial plaquette weight and $K_{\rm W}$ the link convolution. At each fixed cutoff and volume $E^\dagger,v^{1/2},G^{1/2}$ are boundedly invertible, gauge-covariant multiplication operators. Their inverses preserve the physical sections as well. The positive Wilson convolution has strictly positive Peter–Weyl eigenvalues at $\beta>0$. Its selfadjoint square root is injective with dense range on the reducing physical subspace. The product $G^{1/2}L$ is therefore injective with dense range there, and its polar map $U$ in $G^{1/2}L=UT^{1/2}$ is unitary on that space. For any first relative mass mark $M=\mathrm d\Gamma(D_f^{\mathsf T})$ in complementary coordinates the scalar mass insertion preserves the physical sections. Consequently $U^*M^2 U-(U^*MU)^2=0$. Equivalently, if a larger space is used for the codomain, $M$ preserves the closed image and gives the same cancellation. This argument uses no inverse of the compact convolution and requires no uniform inverse estimate. The remaining term besides the sum of (1) is exactly the cyclic covariance, including its equal-time part. [Explicit transfer and shear factorization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/team_20261124/b08/mass_convexity.md#L7-L34) · [Injectivity and the physical polar unitary](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_gauge_matching.md#L14-L18)

Use the fixed complementary-basis unitary to represent the Fock coordinates of (2) as holes. For a positive spectral expansion $S=\sum_n s_n|v_n\rangle\langle v_n|$ put $\rho(U)=\sum_n s_n\|v_n(U)\|^2$. It integrates to one against the spatial Haar reference. Define the one-particle hole matrix $R(U)$ by
$$
 \operatorname{tr}(R(U)H)=
 \sum_n s_n\langle v_n(U),\mathrm d\Gamma(H)v_n(U)\rangle
$$
for each one-particle matrix $H$. The occupation number of a unit one-particle vector is a projection on Fock space, so $0\le R(U)\le\rho(U)I$ almost everywhere. Thus $\int\operatorname{tr}(R(U)H(U))\,dU$ gives the original mean of a multiplication insertion $\mathrm d\Gamma(H(U))$ in (2). No fixed-background four-dimensional Wilson inverse enters this construction.

Let $\Pi_y$ project onto the six modes at spatial site $y$. Define the real symmetric kernel
$$
 K(y,z)=x^2\int\operatorname{tr}\!\left[
 R(U)\left(\operatorname{sym}[B^{-1/2}\Pi_y B^{-1}\Pi_z B^{-1/2}]
 \right)^{\mathsf T}\right]\,dU,\qquad \operatorname{sym}M=(M+M^*)/2. \tag{3}
$$
Spatial translation invariance makes $K(y,z)$ a function of $z-y$. Time translation gives the same kernel on each slice. Let $r=V^{-1}\partial_{\log x}\log Z$ with $V=N_t V_s$ the fine four-volume. The mean of $\mathrm d\Gamma((B^{-1/2}xuB^{-1/2})^{\mathsf T})$ for a one-slice profile $u$ equals $r\sum_y u_y$, by translation and the homogeneous first derivative identity. Polarizing (1) gives
$$
 \begin{aligned}
 E(f,g)&=r\sum_y f_y g_y-\sum_{y,z}K(y,z)f_y g_z\\
       &=c\sum_y f_y g_y+
           \tfrac12\sum_{y,z}K(y,z)(f_y-f_z)(g_y-g_z),\\
 c&=r-\sum_z K(0,z)=V_s^{-1}E(1,1).
 \end{aligned}                                                       \tag{4}
$$
The kernel need not have an entrywise sign. Equation (1) and positivity of the mean of $\mathrm d\Gamma((x^2B^{-2})^{\mathsf T})$ give $0\le c\le r\le6$. The last inequality uses $xB^{-1}\le I$ and the maximum $6V_s$ holes. For cubic running lattices in the cap $|m|\le1/2592$, $\beta=4\log N$, at sufficiently large admitted $N$, one also has $c>1/16$. Indeed the one-slice estimate in PR #268 gives $E(1,1)/V_s\ge(r-1/2)/(8x+1)$ and its signed first-derivative estimate makes this lower bound strictly larger than $1/16$ on that family. [One-slice excess, low-mode count and signed first derivative](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md#L37-L81)

## The local price after subtraction

Use shortest lattice $\ell^1$ distance $d(y,z)$ on the spatial torus and $q=3/(x+3)<1$. The Neumann expansion of $B^{-1}$ has no $z$-to-$y$ matrix elements in terms of degree below $d(y,z)$. Thus on every gauge history
$$
 \|\Pi_y B^{-1}\Pi_z\|\le (x+3)^{-1}\sum_{n\ge d(y,z)}q^n
                         =x^{-1}q^{d(y,z)}.
$$
Each ordered matrix inside (3) has rank at most six and norm at most $x^{-2}q^{d(y,z)}$. Transposition preserves trace norm. Both ordered matrices in the symmetrization satisfy the same bound. Equation (2) therefore gives
$$
 |K(y,z)|\le6q^{d(y,z)}.                                             \tag{5}
$$

Let $0<a\le a_0$ be the cubic spacing. For physical mass profiles $\phi,\psi$ use $f=a\phi/x$, $g=a\psi/x$ so the first additive-mass variations are $a\phi,a\psi$. Extend the time-summed bilinear excess to arbitrary smooth joint tests $F(t_1,y_1;t_2,y_2)$ by its finite kernel. With $F_t(y,z)=F(at,ay;at,az)$ in fine-lattice indices,
$$
 \mathcal E_{a,P}(F)=\frac{a^2}{x^2}
     \sum_t\left[r\sum_y F_t(y,y)-\sum_{y,z}K(y,z)F_t(y,z)\right].    \tag{6}
$$
Both test slots have compact support in $I\times Q$, where $I$ has length $T_0$ and the cube $Q$ has physical side $D$. Embed the chart in each sufficiently large physical torus with its scalar support away from the seam. Extend by zero and periodically continue the test. All original gauge histories remain integrated.

Subtract the exact diagonal reading $\mathcal C_{a,P}(F)=(a^2c/x^2)\sum_{t,y}F_t(y,y)$. Translation and symmetry express $\mathcal E-\mathcal C$ as $a^2/(2x^2)$ times the sum against $K(y,z)$ of
$$
 F_t(y,y)+F_t(z,z)-F_t(y,z)-F_t(z,y).
$$
For $z=y+h$ with a shortest periodic displacement, the fundamental theorem of calculus in each spatial slot bounds this difference by $a^2|h|_1^2p(F)$ with
$$
 p(F)=\max_{i,j=1,2,3}\|\partial_{y_1^i}\partial_{y_2^j}F\|_\infty .
$$
For a given $h$ at most $2(D+a_0)^3/a^3$ starting sites give a nonzero difference, since either $y$ or $y+h$ must be in the spatial support cube. There are at most $(T_0+a_0)/a$ times. Choose one centered shortest displacement per residue, using either sign at a tie. For $x\ge x_->0$ set $q_*=3/(x_-+3)$ and $M_2(q_*)=\sum_{h\in\mathbb Z^3}|h|_1^2q_*^{|h|_1}<\infty$, equivalently $(q\partial_q)^2[(1+q)/(1-q)]^3$ at $q=q_*$. From the counts and (5),
$$
 \boxed{
 |\mathcal E_{a,P}(F)-\mathcal C_{a,P}(F)|
 \le \frac{6}{x_-^2}(D+a_0)^3(T_0+a_0)M_2(q_*)\,p(F).}              \tag{7}
$$
The four powers of $a$ required by the site count come from the two mass insertions and the mixed difference. In particular (7) bounds the *actual unsubtracted* hole excess on every $F$ vanishing on the spacetime diagonal. It passes to the cutoff limsup and then to the outer physical-period limsup with the same constant. The real polarized formulas extend complex-linearly in the joint test.

## The residual is local in any cutoff limit

In the centered representatives used above, define a real symmetric matrix
$$
 b_{ij}(a,P)=\frac{1}{2x^2}\sum_h K(0,h)h_i h_j,\qquad
 |b_{ij}(a,P)|\le3M_2(q_*)/x_-^2 .
$$
Write $D_{ij}F=\partial_{y_1^i}\partial_{y_2^j}F$ and let $p_3(F)$ be the maximum sup norm of one additional spatial derivative, in either slot, of these nine functions. On the periodized smooth test, the four-value difference equals $a^2\sum_{ij}h_i h_j$ times the respective averages of $D_{ij}F$ at the pair of positions $(ay+u ah,ay+v ah)$ over $(u,v)\in[0,1]^2$. Relative to $D_{ij}F(at,ay;at,ay)$, each average costs at most $a|h|_1p_3(F)$ by integrating $u+v$. The difference and the diagonal approximation both vanish unless $y$ or $y+h$ lies in $Q$. Put $M_3(q)=\sum_h |h|_1^3q^{|h|_1}<\infty$, summing over $\mathbb Z^3$. Then
$$
 \left|(\mathcal E_{a,P}-\mathcal C_{a,P})(F)
      -\sum_{ij} b_{ij}(a,P)\,a^4\sum_{t,y}D_{ij}F(at,ay;at,ay)\right|
 \le a\,\frac{6(D+a_0)^3(T_0+a_0)}{x_-^2}M_3(q_*)p_3(F).             \tag{8}
$$
Each residue displacement has one chosen lift and (8) holds for either shortest choice at ties. Changing the choices can move $b_{ij}$ by at most a constant times $\sum_{|h|_1\ge N_{\min}/2}|h|_1^2 q_*^{|h|_1}$, where $N_{\min}$ is the smallest spatial period in sites. This tail tends to zero in every inner refinement at fixed positive physical periods.

Thus along any cutoff subsequence with $b_{ij}\to b_{ij}^*$ the residual on *every* smooth compact joint test converges to $\sum_{ij}b_{ij}^*\int D_{ij}F(t,y;t,y)\,dt\,d^3y$. Finite-dimensional boundedness supplies such subsequences, and ordinary Riemann convergence handles the diagonal readings. The same compact set of matrices bounds subsequent physical-volume limits. In particular this term has vanishing limit for tests supported off the full diagonal, independently of the choice of subsequence. Its possible limits are second spatial derivatives of diagonal contact terms. The argument does not determine the matrix uniquely.

For a fixed nonzero smooth real $\phi$, the full unrenormalized logarithmic-mass Hessian on the cited cubic running family satisfies
$$
 \left.\partial_u^2\log Z\big[x\exp(u a\phi/x)-1\big]\right|_0
 \ge \frac{a^2}{16x^2}\sum_{t,y}\phi(at,ay)^2 .                      \tag{9}
$$
At fixed physical period the right side grows at least as a positive constant times $a^{-2}$, since $a^4\sum\phi^2\to\int\phi^2$. The particular excess itself on this test is of order $a^{-2}$ by (4)–(7). Equation (9) includes the contact coming from the second derivative of the exponential mass coordinate. A linear additive-mass perturbation has a different Hessian. [Full local logarithmic-mass Hessian, equation (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md#L90-L124)

The exact coefficient $c$ depends on the state and may depend on the physical periods. A single prescribed local renormalization scheme requires control of that dependence at the precision of the $a^{-2}$ divergence, together with a bound for the cyclic covariance of the same Hessian at positive stiffness. Equation (7) supplies one local signed-law seminorm and leaves those estimates open.

## A contact floor at every positive gauge coupling

The [signed pressure bound](signed_pressure.md) also makes the quadratic contact obstruction uniform in the gauge coupling. For every \(\beta>0,\ |m|\le1/2592\), all spatial sides \(N_i\ge64\) and \(N_t\ge2\), on the actual signed law,
\[
  E(f,f)\ \ge\ \frac{r-1/100}{128x+1}\sum_y f_y^2
             \ >\ \frac{1}{10000}\sum_y f_y^2                         \tag{10}
\]
for a nonzero real spatial profile on a single time slice. In particular \(c>1/10000\). The stronger \(1/16\) bound on the earlier running cubic family keeps its original scope.

To prove (10), let \(P_<\) select eigenvalues of \(W_s\) below \(\delta=1/128\) on a fixed spatial gauge configuration. At each site, functional calculus gives \(P_<\le e^{64\delta}e^{-64W_s}\). Expand the latter heat kernel in walks. In each closed walk the spin-color transport is unitary, with absolute trace at most six. The positive scalar walk has return diagonal equal to the product of the three one-dimensional heat-kernel averages. For signed representatives of each momentum use \(1-\cos(2\pi k/N_i)\ge 8k^2/N_i^2\); the sum on each side of zero is bounded by its half-line Gaussian integral. This proves the sitewise inequality
\[
 \operatorname{tr} P_<(y,y)
 \le 6e^{1/2}\prod_{i=1}^3 (N_i^{-1}+\sqrt{\pi/512}) < 1/100 .
\]
Indeed \(\pi<22/7,\ \sqrt{\pi/512}<1/12,\ 1/64+1/12<1/10,\ e^{1/2}<5/3\). This changes the heat time and the threshold in the earlier [local scalar susceptibility proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md#L105-L128).

Now \(W_s B^{-1}\ge(I-P_<)/(128x+1)\). In the one-particle expression \(Q-D^2=xB^{-1/2}fW_s B^{-1}fB^{-1/2}\), the normalized physical mean of the unprojected comparison term \(\mathrm d\Gamma(Q^{\mathsf T})\) is \(r\sum f^2\). The low-mode term has physical mean at most \(\operatorname{Tr}(P_<f^2)<\sum f^2/100\): use \(xB^{-1}\le I\), the hole occupation bound by the one-particle trace, and the sitewise estimate before gauge integration. This gives the first inequality in (10). The arbitrary-coupling slope gives \(r\ge x/40\), so \(r-1/100>1/75\) and \(128x+1<130\). Hence the lower coefficient exceeds \(1/9750>1/10000\).

The centered cyclic trace covariance is positive semidefinite on a family of real, time-dependent profiles by the paired-transfer-eigenvalue argument in the same source. Summing (10) therefore gives the same \(1/10000\) lower bound times \(\sum_{t,y} f_t(y)^2\) for the **full** log-mass Hessian in that profile. In the convention \(f=a\phi/x\), the bound is \(a^{-2}(a^4\sum\phi^2)/(10000x^2)\) on the full rectangular family once the fixed physical spatial lengths contain 64 lattice spacings. Thus the need to pay the quadratic contact persists throughout the allowed coupling window, already at fixed physical period. This Hessian includes the nonlinear log-mass derivative's explicit same-site term. The result does not separate the linearly coupled scalar covariance or bound its renormalized residual from above.
