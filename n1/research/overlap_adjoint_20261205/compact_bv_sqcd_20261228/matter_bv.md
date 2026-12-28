# The matter contact table and its classical master action

We fix the relative phases in the [finite integral](regulator.md), derive the quadratic matter antifield term, and retain the actual breaking of the finite overlap law. The classical calculation checks the interacting target with its auxiliaries eliminated. It does not take a quantum limit.

## 1. Fields and coefficients

Use the [BV conventions](bv.md), $t_a=dW(T_a)$ real skew and $\sigma=\pm1$. Write $u_+=\phi$, $u_-=\bar\phi$, $p_\sigma=P_\sigma\psi$, $z_\sigma=P_\sigma z$. Denote the derivatives of the holomorphic superpotential on $u_+$ and its conjugate on $u_-$ by $w_\sigma$, $W''_\sigma$. Thus vectors $u_\sigma,w_\sigma$ transform in the complexification of the real representation, with the **bilinear** pairing for a transpose. Use Wirtinger derivatives on the real integral. Put
$$
 b_\sigma=-i\sigma\sqrt2,\quad d_\sigma=-2b_{-\sigma},\quad
 e_\sigma=2b_\sigma,\quad \kappa=-2ig,\quad
 a_\sigma=-g b_\sigma/2=i\sigma g/\sqrt2 .
$$
In particular $a_\sigma u_{-\sigma}^T t_a$ is exactly $y_\sigma Y^\sigma_a$ of (8) for the chosen real $y_\sigma=g/\sqrt2$. Use $\mu_a=i u_-^T t_a u_+$ and $h=\Gamma z$.

For the classical comparison take $\nabla_\mu=\partial_\mu+A_\mu^a t_a$, $[\nabla_\mu,\nabla_\nu]=F_{\mu\nu}^a t_a$, and the corresponding adjoint connection for $\lambda$. In (1) below $\slashed\nabla$ denotes the continuum operator. The logarithmic weight, in the positive-exponent convention, is
$$
\begin{aligned}
 S_0=\int\!d^4x\ \bigg\{&
 -\frac1{4g^2}\sum_{\mu,\nu,a}(F_{\mu\nu}^a)^2+
 \tfrac14\lambda^TC\slashed\nabla\lambda+\tfrac14\psi^TC\slashed\nabla\psi
 -(\nabla_\mu u_-)^T\nabla_\mu u_+-\tfrac{g^2}2\sum_a\mu_a^2-w_-^T w_+\\
 &+\sum_\sigma\left[
 a_\sigma(u_{-\sigma}^T t_a)_i(\lambda^a)^T C p_\sigma^i+
 \tfrac14(W''_\sigma)_{ij}(p_\sigma^i)^T C p_\sigma^j\right]\bigg\}.
                                                                            \tag{1}
\end{aligned}
$$
The actual continuum ghost is constant. Work modulo total derivatives on flat space, for instance with compact support. The table is
$$
\begin{aligned}
 Q A_\mu^a&=g z^TC\gamma_\mu\lambda^a,\qquad
 Q\lambda^a=\tfrac2g\gamma(F^a)z+\kappa h\mu_a,\\
 Q u_\sigma^i&=b_\sigma z^TC p_\sigma^i,\qquad
 Q p_\sigma^i=d_\sigma P_\sigma\gamma_\mu z\,(\nabla_\mu u_\sigma)^i
                         +e_\sigma z_\sigma w_{-\sigma}^i .
                                                                            \tag{2}
\end{aligned}
$$
The even commuting spinors do not change the odd Leibniz rule for $Q$. In this complexified table a real auxiliary contour is only needed if auxiliaries are actually integrated.

## 2. Why the interaction fixes the phase

**Proposition.** $QS_0=0$ for every compact gauge algebra and real color space as above and invariant $\mathcal W$. The proof also applies to paired complex representations through realification.

Here is the cancellation by independent field contents. After one integration by parts varying a positive Majorana kinetic term gives $(Q\eta)^TC\slashed\nabla\eta/2$ plus the connection variation with its odd coefficient placed on the left. The pure gauge and curvature variations cancel using $\gamma^{\rho\sigma}\gamma^\mu$ and the covariant Bianchi identity. In detail the curvature shift gives $-z^TC\gamma(F)\slashed\nabla\lambda/g$. Moving the derivative onto $F$ gives $-z^TC\gamma^\nu\lambda^a(\nabla_\mu F_{\mu\nu})^a/g$, opposite the gauge variation. The cubic gluino term vanishes by the symmetric three-spin identity
$\sum_\mu(C\gamma_\mu)_{i(j}(C\gamma_\mu)_{kl)}=0$,
since the color bracket and the odd signs symmetrize the three slots.

* The scalar gradient with $\nabla p_{-\sigma}$ has coefficient $-b_{-\sigma}-d_\sigma/2=0$. The antisymmetric gamma part of the fermion gradient after integration by parts gives $+(d_\sigma/2)(u_\sigma^T t_a)_i z^TC\gamma(F^a)p_{-\sigma}^i$. Varying the Yukawa gluino gives $-2a_{-\sigma}/g$ on the same tensor. This fixes $a_\sigma$ once the scalar contact is chosen.
* Put $l_\sigma^a=z^TC P_\sigma\gamma_\mu\lambda^a$, $A_\sigma^a=u_{-\sigma}^T t_a\nabla_\mu u_\sigma$ in this bullet, with $\mu$ summed. The scalar connection variation is $g(l_++l_-)(A_++A_-)$. The moment shift of the gluino kinetic term gives $-g(l_+-l_-)(A_+-A_-)$ because $\nabla_\mu\mu_a=i(A_+^a-A_-^a)$. Their sum is $2g\sum l_{-\sigma} A_\sigma$. The Yukawa gradient variation contributes $-a_\sigma d_\sigma=-2g$ to each.
* $Q\mu_a=i\sum_\sigma\sigma b_\sigma (u_{-\sigma}^T t_a)_i z^TC p_\sigma^i$. On these rows the D potential and the moment part of $Q\lambda$ give $-ig^2\sigma b_\sigma+\kappa\sigma a_\sigma=0$.
* The matter connection variation in its kinetic term cancels the scalar variation in the Yukawa vertex by
$$
 \tfrac14\sum_\mu(z^TC\gamma_\mu\lambda)\psi_i^TC\gamma_\mu t_{ij}\psi_j
   =\sum_{\sigma,i,j}(z^TCp_{-\sigma}^i)t_{ij}(\lambda^TCp_\sigma^j) .        \tag{3}
$$
Here $t$ is any skew matrix and $a_\sigma b_{-\sigma}=-g$. For the coefficient ordered as $\lambda_j\psi_k^1\psi_l^2$ at $t_{12}=1$, the left spin tensor is $\frac12\sum_\mu(C\gamma_\mu)_{ij}(C\gamma_\mu)_{kl}$ with $i$ the ghost index. The right one is
$-\sum_\sigma[(CP_{-\sigma})_{ik}(CP_\sigma)_{jl}+(CP_{-\sigma})_{il}(CP_\sigma)_{jk}]$.
The [exact checker](check_bv.py) compares all entries.
* The terms with $W''_\sigma\nabla u_\sigma$ cancel by $e_{-\sigma}+d_\sigma=0$ after differentiating the gradient of $\mathcal W$. The terms with $W''_\sigma w_{-\sigma}$ cancel by $e_\sigma/2=b_\sigma$. Invariance gives $u_\sigma^T t_a w_\sigma=0$, eliminating the auxiliary part of the Yukawa variation, and justifies covariant differentiation of $w_\sigma$. The differentiated Hessian is fully symmetric in flavor with a totally antisymmetric three-spin contraction in a two-dimensional Weyl space, hence zero.

These equalities show why choosing $b_+=b_-=\sqrt2$ while keeping both $y_\sigma$ real would fail. It passes the free scalar-gradient check but violates the curvature-Yukawa equation.

## 3. On-shell square and the classical BV equation

Define the following **symmetric** Hessians on all sites and colors, with identities on the internal indices:
$$
 M_\lambda=4hh^T,\qquad M_\psi=-8(z_+z_-^T+z_-z_+^T).
$$
For each field $f$ use $P_\nu^{\rm cov} A_\mu=F_{\nu\mu}$ and $P_\nu^{\rm cov} f=\nabla_\nu f$ on the other columns. Then
$$
 (Q^2+2v_\nu P_\nu^{\rm cov})f=
 \begin{cases}
   -M_\eta\,\partial^L_\eta S_0,&f=\eta=\lambda,\psi,\\
   0,&f=A,u_+,u_- .
 \end{cases}                                                                 \tag{4}
$$
Here $\partial_\eta^L$ is the variational derivative. The gauge field uses [the spin identities (8)](bv.md#3-the-quadratic-antifield-is-fixed-by-the-full-spin-symbol) and $z^TC\gamma_\mu h=0$. For the scalar use $b_\sigma d_\sigma=-4$, $z^TC P_\sigma z=0$ and $z^TC P_\sigma\gamma_\mu z=v_\mu/2$. The extra gluino term $\kappa h Q\mu_a$ cancels $M_\lambda$ times the gluino derivative of the Yukawa term since $4\sigma a_\sigma=-2g\sigma b_\sigma$. The pure derivative term is (8) with the covariant derivative.

For the matter spinor the kinetic calculation is exactly
$$
 -4P_\sigma\gamma_\mu zz^TC P_\sigma+2v_\mu P_\sigma
                                  +P_\sigma M_\psi C\gamma_\mu/2=0 .
$$
For the variation of the connection use
$\sum_\mu P_\sigma\gamma_\mu z z^TC\gamma_\mu=-2 z_\sigma z^TC P_{-\sigma}$.
The resulting coefficient of $(t_a u_\sigma)^i z_\sigma z^TC P_{-\sigma}\lambda^a$ is $-2g d_\sigma=4g b_{-\sigma}$. The left matter derivative of the Yukawa term has coefficient $a_{-\sigma}(u_\sigma^T t_a)_i C P_{-\sigma}\lambda^a$. Multiplication by $P_\sigma M_\psi$ gives $8a_{-\sigma}=-4g b_{-\sigma}$ on the same tensor. Finally $e_\sigma b_{-\sigma}=4$ cancels $-8/2$ on the $W''_{-\sigma}$ equation row. This proves (4).

For an ordinary-translation presentation introduce the odd site ghost $c(x)$ in the continuum, the constant ghosts $z,\tau$, and use
$$
 \begin{aligned}
 s f&=G(c)f+Q f+\tau^\mu\partial_\mu f,\\
 s c&=c^2+\tau^\mu\partial_\mu c+2v^\mu A_\mu,\quad
 s\tau^\mu=2v^\mu,\qquad s z=0,\\
 G(c)A_\mu&=-\nabla_\mu c,\qquad G(c) f=c_R f\quad\text{on matter and adjoint columns}.
 \end{aligned}                                                               \tag{5}
$$
Indeed $\partial_\nu+G(A_\nu)=P_\nu^{\rm cov}$, so the extra term in $sc$ is required in this presentation. Squaring (5) cancels $c^2$ and $\tau\partial c$ in $s^2 f$, leaving (4). In $s^2c$ the leftover is $2v^\mu Q A_\mu=0$ by $\sum_\mu v^\mu z^TC\gamma_\mu=0$. This is the same three-spin identity. Thus the integrated local functional
$$
 S_{\rm cl}=S_0+\sum_i(-1)^{p_i}q_i^*s q^i+
 \tfrac12\sum_{\eta=\lambda,\psi}\int d^4x\ \eta^{*T}M_\eta\eta^*
                                                                            \tag{6}
$$
solves $(S_{\rm cl},S_{\rm cl})=0$. Pairings in the middle term include spacetime integrals for local fields and a single pairing for each global ghost. To see the last possible condition, the gauge and translation actions preserve both Hessians, using integration by parts. The field variations involving fermions differentiate into the Hessians through $z^TC\gamma_\mu h=0$ and $z^TC P_\sigma M_\psi=0$. The remaining field variations and $s c$ have no fermion dependence. Thus the bracket of the linear and quadratic terms vanishes. The quadratic term has zero self bracket. Equations (2) and (4) of this argument give the scalar and linear-antifield equations respectively. This is a classical master equation modulo total derivatives, with no infinite-dimensional $\Delta$ assumed. For independent algebraic auxiliaries $B$ real and $F_\pm$ conjugate complex, integrating the normalized Gaussian with exponent $-B^2/2-F_-F_+$ and shifts $2h B$ on $\lambda$, $2i b_\sigma z_\sigma F_\sigma$ on $p_\sigma$ gives the two quadratic terms by completing the square. This last observation checks their relative sign.

## 4. Pullback to the interacting lattice

Use the **finite** prescription (4)–(6) of [the compact BV calculation](bv.md#2-one-rigid-source-with-the-correct-seam), not (5) above. Keep $Q U$ there, add $\kappa h\mu$ in $Q\lambda$, and use (2) on matter with signed spin sections $z_x$ and the periodic central scalar difference. $P_\nu$ on $u,\psi$ is the corresponding central covariant difference, with the spin cut on $\psi$. Hold $X_\eta$ fixed under $P,Q$ as independent algebraic variables and include their gauge transformations. This is a definite contact choice. For example $Q^2 u_\sigma=-2v_\nu\nabla^c_\nu u_\sigma$ exactly, also across the cuts.

Put $H_1$ equal to the finite lift and $H_2$ equal to the last term of (6) as a site sum. The weighted equation is [BV (10)](bv.md#4-the-entire-weighted-master-defect), summing the last term also over $\psi$ with $M_\psi$. The proof is unchanged since $M_\psi$ is site-constant, the matter shift contains no fermion and $z^TC P_\sigma M_\psi=0$. Every self-derivative in $Q$ vanishes, the independent $X$ have zero $Q$ variation, and $P$ is trace free on the new columns. In particular the first ghost coefficient, with $A$ the whole skew matrix in (8) of the regulator and $\Psi$ all odd physical and auxiliary coordinates, is
$$
 Q\rho=e^{-S_s}e^{\Psi^TA\Psi/2}
 \left[QW-W QS_s+
 W\left((Q\Psi)^TA\Psi+
               \tfrac12\sum_{j\ {\rm even}}(Q q^j)\Psi^T(\partial_j A)\Psi\right)\right].
                                                                            \tag{7}
$$
Here $W$ outside $A$ denotes the plaquette weight. Differentiate **each** matter hop and Yukawa factor as well as the overlap sign, collar and scalar potential. Formula (7) applies also to the alternatives in [the zero bare mass calculation](massless.md) with the changed functions. It is not legitimate to discard their force terms.

To spell out the second row, define $E_\eta$ by $\rho E_\eta=\partial^L_\eta\rho$. At $\tau=0$ the link row is (12) of the pure calculation, the scalar rows vanish, and the new spinor rows before the overall minus are $\rho$ times
$$
 \begin{aligned}
 R\lambda^a &=
  \tfrac2g\gamma(QF^a)z+\kappa h Q\mu_a+2v_\nu\nabla^c_\nu\lambda^a+
                                                   M_\lambda E_{\lambda^a},\\
 P_\sigma R\psi &=
  d_\sigma P_\sigma\gamma_\mu z\,
    [\nabla^c_\mu(Q u_\sigma)+(Q\nabla^c_\mu) u_\sigma]
     +e_\sigma z_\sigma W''_{-\sigma}Q u_{-\sigma}
     +2v_\nu\nabla^c_\nu p_\sigma+P_\sigma M_\psi E_\psi .                     \tag{8}
 \end{aligned}
$$
$Q\nabla^c$ here varies transports only. Use the ordinary periodic continuation of the product $z^TCp$ and the spin continuation of $p$ alone. The equations $E_\eta$ contain $CD\eta$ and the derivatives of (8) of the regulator in the **summed** columns $L$; one cannot replace $L$ by $\eta$. For example the gluino moment cancellation now leaves $M_\lambda\sum_\sigma a_\sigma(u_{-\sigma}^T t_a)_i C P_\sigma X_\psi^i$ in addition to the pure row for the unsaturated Yukawa choice. These are genuine auxiliary contacts. They are integrated with the same polynomial as the rest. Equivalently one can push forward $\rho e^H$ and its full defect along $X^*=0$ using [the source rule](sources.md). A pushforward of the logarithm or an expectation of the bare table alone misses connected terms.

The integrated identity from (7) uses smoothness and Gaussian decay, or the moment bounds of the stated alternative. Finite identities, (8), and the formal classical equation (6) give a target and a list of breakings. A quantum master equation of a limiting SQCD functional requires simultaneous control of these source-weighted breakings and counterterms on the same physical trajectory.
