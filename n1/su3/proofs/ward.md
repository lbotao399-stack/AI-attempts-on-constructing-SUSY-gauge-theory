# Traceless clover, the octet force and the untwisted finite Ward law

OpenAI Codex, 2027-01-01. E02, E03, E04 and E06. Baseline
[current identity](../../research/overlap_adjoint_20261205/ward20_current_and_defect.md),
[derivative](../../research/overlap_adjoint_20261205/ward20_source_derivative.md)
and [all-axis corrections](../../research/overlap_adjoint_20261205/overlap_spin_currents_dec25.md).
Keep [finite](finite.md) throughout with $0\le m\le1$. Write $g^2=6/\beta$
when $\beta>0$. The direction $X_{e,a}$ here uses $T_a=-it^a$, hence
is minus the derivative used in finite §6. Set $R_e=R(U_e)$.

## 1. Gauge force and central divergence

For a plane $\rho<\sigma$ use the four oriented unit loops based at $x$
with words the cyclic shifts of $(+\rho,+\sigma,-\rho,-\sigma)$.
Define $\Pi_0 Y=Y-I\operatorname{tr}(Y)/3$ and
\[
 F_{\rho\sigma}(x)=\tfrac18\Pi_0\sum_{p\in{\rm clover}}(U_p-U_p^*),
 \qquad F_{\sigma\rho}=-F_{\rho\sigma},\quad F=F^aT_a .
\]
The projection is essential for SU(3). Put
$G_x^a=\sum_{\rho<\sigma}\gamma_\rho\gamma_\sigma F_{\rho\sigma}^a(x)$,
$S_\mu(x)=\sum_a G_x^a\gamma_\mu\lambda_x^a$ and
$J(x)=\sum_a(\lambda_x^a)^TC G_x^a$.
Since $\operatorname{tr}T_a T_b=-\delta_{ab}/2$, the current equals
$-\sum_{\rho,\sigma}\gamma^{\rho\sigma}\gamma_\mu
\operatorname{tr}(F_{\rho\sigma}\lambda)$ for
$\gamma^{\rho\sigma}=[\gamma_\rho,\gamma_\sigma]/2$, and likewise
$J=-\sum_{\rho,\sigma}\operatorname{tr}(\bar\lambda F_{\rho\sigma})
\gamma^{\rho\sigma}$ with $\bar\lambda^a=(\lambda^a)^TC$.

For any matrix or scalar $Y$ define
$\mathcal X_\nu^a Y=X_{(x,\nu),a}Y+
(R_{x-\hat\nu,\nu}^T)_{ab}X_{(x-\hat\nu,\nu),b}Y$.
Write $W=G_\beta$, $S_W=2\sum_p(3-\Re\operatorname{tr} P_p)$.
The full weighted force is defined without a logarithm,
\[
 WE_\nu^a=\tfrac{g^2}2\mathcal X_\nu^a W
 =-\tfrac12 W\mathcal X_\nu^a S_W+
 \tfrac{g^2}2 e^{6\beta V-S_W/g^2}
 \sum_p(\mathcal X_\nu^a w(P_p))\prod_{q\ne p}w(P_q).
\]
This follows from $\beta/3=2/g^2$. Replace each forward occurrence
by $T_aU_e$ and each reverse by $-U_e^{-1}T_a$, taking the real
trace for $S_W$. In the clover apply $\Pi_0$ also to the variation.

Use $\nabla_\mu=(T_\mu-T_\mu^*)/2$ with periodic adjoint hops on $F$
and the four signed shifts on spinors. Write $K=\sum\gamma_\mu\nabla_\mu$
and $\partial_\mu$ for the centered scalar difference with the
appropriate seam. For either sign let $\Delta_\mu^\pm$ denote the
corresponding transported neighbour minus the original field.
Define
\[
\begin{split}
 R_p&=\tfrac12\sum_{\mu,a,\pm}(\pm1)(\Delta_\mu^\pm G^a)
                    \gamma_\mu(\Delta_\mu^\pm\lambda^a),\\
 R_b&=\tfrac12\sum_{\mu,\rho,\sigma,a}
      \gamma^{[\rho}\gamma^\sigma\gamma^{\mu]}
           (\nabla_\mu F_{\rho\sigma})^a\lambda^a,\\
 R_f&=-\sum_{\nu,a}\gamma_\nu
       (\sum_\mu\nabla_\mu F_{\mu\nu}-E_\nu)^a\lambda^a,\qquad
 R=R_p+R_b+R_f .
\end{split}
\]
The brackets denote normalized antisymmetrization. Expand each product
of shifted factors into the value, the two linear differences and the
product difference. The latter gives $R_p$. Multiplication of
$\gamma^{\rho\sigma}\gamma_\mu$ gives the three-blade plus
$\delta_{\sigma\mu}\gamma_\rho-\delta_{\rho\mu}\gamma_\sigma$.
The two linear terms are therefore $R_b-\gamma_\nu(\nabla_\mu
F_{\mu\nu})^a\lambda^a$ and $G^a(K\lambda)^a$.
Summing repeated labels gives the exact identity
\[
 \partial_\mu S_\mu=
 -\gamma_\nu E_\nu^a\lambda^a+2G^a(D_m\lambda)^a
 -2mG^a\lambda^a+G^a([K-2(1-m)D]\lambda)^a+R. \tag{1}
\]
It is an identity after multiplication by the gauge weight, including
at its zeros.

## 2. The separated identity and the single vacuum diagonal

With the current placed first, Berezin differentiation of
$e^{\lambda^TM_m\lambda/2}O$ gives
$\langle(D_m\lambda)_i O\rangle=-\sum_j(C^{-1})_{ij}
\langle\partial_{\lambda_j}O\rangle$. For an AP test $f$ and
$O=h(U)\lambda$ with disjoint row support this yields
\[
 -\sum_{x,\mu}(\partial_\mu f)(x)\langle S_\mu(x)O\rangle
 =\sum_x f(x)\langle
 [-\gamma_\nu E_\nu^a\lambda^a-2mG^a\lambda^a
  +G^a([K-2(1-m)D]\lambda)^a+R](x)O\rangle .
\]
Indeed the pairing is periodic across every seam. For coincident
rows retain $-2G^a C^{-1}\partial_{\lambda^a}O$ inside the expectation.
These identities pass to $m=0$ at each fixed box by the compact
weighted polynomial bounds and strict $Z_0>0$. At zero mass each
chiral kernel dimension is even by $J$ times conjugation in finite §3
(here $J$ denotes the spin intertwiner). A kernel of dimension two
would have index $\pm2$, impossible at zero flux by [flux §5](flux.md).
The vacuum and two-row coefficients thus get contributions only from
invertible fields. This observation cannot be used to drop higher
saturated coefficients.

For $O=J(y)$ the contact is $-2\delta_{xy}\langle\sum_a(G_x^a)^2\rangle$.
Indeed the derivative of $\bar\lambda$ supplies $C$ and cancels
$C^{-1}$, including the colour delta. Equal blades square to $-1$,
incident distinct blades anticommute and complementary ones give the
orientation sign times $\Gamma$. Thus
\[
 \sum_a(G_x^a)^2=-E_F I+
 \tfrac14\sum_{a,\rho,\sigma,\kappa,l}\varepsilon_{\rho\sigma\kappa l}
 F_{\rho\sigma}^a F_{\kappa l}^a\Gamma,\qquad
 E_F=\sum_{a,\rho<\sigma}(F_{\rho\sigma}^a)^2 .
\]
The four clovers transform as oriented planes. One axis reversal
negates the epsilon contraction while preserving the physical integral
by [mixing §1](mixing.md). Translation invariance gives the actual
vacuum contact $\delta_{xy}\mathsf M_m$ with
$\mathsf M_m=2\langle E_F(0)\rangle_m I_4$.
Equivalently $V^{-1}\sum_{x,y}e^{ip\cdot(x-y)}\mathscr C_m(x,y)
=\mathsf M_m$ at opposite AP momenta. By finite §1 the HS norm
of every clover is at most $1/120$ since projection decreases that norm.
Then $E_F\le12/120^2$ and $\|\mathsf M_m\|\le1/600$ by positivity.

On a fixed physical torus use the dimensionless $S,J$ above with
engineering powers $a^{-9/2},a^{-7/2}$ for divergence and spectator.
The two volume elements cancel these powers. For a smooth joint dual
test $\Phi$ the diagonal $\phi(u)=\Phi(u,u)$ is periodic. Subtract
$a^{-4}\mathsf M_m\int\phi(u)\,du$ from
$\mathsf M_m\sum_x\phi(ax)$. Fourier expansion in unit-period
coordinates leaves exactly the nonzero aliases, bounded componentwise by
\[
 \frac{V}{600 N_{\min}^{s}}\,
 \sup_k(1+|k|)^s\|\widehat\phi(k)\|
 \sum_{k\in\mathbb Z^4\setminus0}|k|^{-s},\qquad s>4.
\]
For a fixed shape and $s=6$ this is $O(a^2)$. Multiply both sides
by any field-convention factors, e.g. $1/2$ for using two canonical
free field normalizations from finite §2 and $g^{-2}$ for two
inverse-coupling normalizations. Logarithmic running preserves vanishing.
The same diagonal cannot replace a fluctuating operator amid other
spectators.

## 3. Actual original-link derivative, including the scalar

To display the lifted terms separately, at unchanged resolution put
$Q_0=3I/4+(T_1+T_1^*)/8$. This auxiliary differs from the physical
block. It is real symmetric, spin independent and $1/2\le Q_0\le1$.
Insert a normalized Gaussian of precision $C$ with mean $Q_0\lambda$.
Set $L_0=D_m+Q_0^TQ_0$, $G_0=L_0^{-1}$, $A=C(1-Q_0G_0Q_0^T)$,
$p=\mathrm{Pf}(CL_0)$. Accretivity gives $\Re L_0\ge1/4$.
The same homotopy as in [lift §4](lift.md) gives $p>0$.
Completing the square gives new field $\chi$ with matrix $A$,
conditional mean $G_0 Q_0^T\chi$ for $\lambda$ and ordered covariance
$-G_0 C^{-1}$. The kernels correspond by $\chi=Q_0\lambda$ and
$\lambda=G_0Q_0^T\chi$.

Write $I_k(r_1,\ldots,r_k)$ for the unnormalized integral of those
ordered rows against $\exp(\chi^TA\chi/2)$. They are complementary
minors by finite §4. For current row $F_1$ and spectator $F_2$, for
example a component of $\sum h(x)G_x^a(Q_0\lambda)_x^a$, set
$r_i=F_iG_0Q_0^T$, $k=-F_1G_0 C^{-1}F_2^T$.
The original coefficient is $P_2=p[k I_0+I_2(r_1,r_2)]$.
For any original link derivative denoted by a dot,
\[
\begin{split}
 \dot P_2={}&\tfrac12\operatorname{Tr}(G_0\dot L_0)P_2+
 p\bigg[\dot k I_0+ I_2(\dot r_1,r_2)+I_2(r_1,\dot r_2)\\
 &+\sum_{i<j}\dot A_{ij}
   \{k I_2(e_i,e_j)+I_4(e_i,e_j,r_1,r_2)\}\bigg].
\end{split}
\]
Here $e_i$ are coordinate rows. Differentiate each factor of
$k,r_i,A$ by the product rule including both endpoints, using
$\dot G_0=-G_0\dot L_0G_0$,
$\dot L_0=(1-m)\dot D+\dot Q_0^TQ_0+Q_0^T\dot Q_0$.
The forward transport derivative is $(\operatorname{ad}T_a)R_e$,
the backward derivative $-R_e^T\operatorname{ad}T_a$. Use the unchanged
seam signs and $1/8$ for the differentiated shifts of $Q_0$.
Differentiate each clover occurrence by §1, including the spectator
average and all variable rows. For $\dot D$ use the convergent marked
series in finite §2. The derivative of the Gaussian inserts the
ordered pair of coordinate fields shown. Only the gapped scalar
uses an inverse in its log derivative. Substitution into finite §6
gives $0=\int[(\dot h W+h\dot W)P_2+h W\dot P_2]$ for any smooth
test $h$, including at mass zero.

Here is a witness with fixed external colour frames. On the AP $2^4$
box take identity links and $m=1/2$, $M_*=CD_{1/2}(1)$.
Use $u,v$ with opposite phases $e^{-ipx}/4,e^{ipx}/4$,
$p=(\pi/2,\ldots,\pi/2)$, spin slots 1 and 3, colour slots 1 and 2.
Take fixed rows $u^TM_*,v^TM_*$. Colour diagonality gives $P_2=0$.
At this invertible point the derivative divided by $\mathrm{Pf}(M_*)$
is $-u^T\dot M v$ by differentiating the inverse. For a simultaneous
left $T_3$ variation of all direction-one links on that momentum,
$X=3+i\sum\gamma_\mu$, $\dot X=-i\operatorname{ad}T_3$ and
$(H^2)^{\displaystyle\cdot}=-6i\operatorname{ad}T_3$ at $H^2=13$.
Thus $\dot D_{1/2}=i(-13+3X)\operatorname{ad}T_3/(52\sqrt{13})$.
Since $(\operatorname{ad}T_3)_{12}=-1$ and
$(C\sum\gamma_\mu)_{13}=i-1$, each of the 16 equal individual
link derivatives has ratio $3(1-i)/(832\sqrt{13})$.
Equality follows by translation of opposite phases. All octet modes
are present, with $\mathrm{Pf}(M_*)=(5/8+9/(8\sqrt{13}))^{128}$.
This witness is an unaveraged tensor, as required for the derivative.

## 4. One full regulated variation

Use a commuting four-component AP parameter $\xi$ and place the odd
infinitesimal on the left. Define an odd derivation by
\[
 Q_\xi U_e=v_e^aT_aU_e,\quad
 v_{x\mu}^a=\tfrac g2\{\lambda_x^{aT}C\gamma_\mu\xi_x+
 R_{x\mu}^{ab}\lambda_{x+\hat\mu}^{bT}C\gamma_\mu\xi_{x+\hat\mu}\},
 \qquad Q_\xi\lambda_x^a=\tfrac2g G_x^a\xi_x.
\]
The link coefficient is periodic since both spin signs cancel. The
shift is AP. The endpoint transports give site-gauge covariance.
There is zero Haar divergence since
$\sum_a(\operatorname{ad}T_a)_{ab}=0$ and the first endpoint is link
independent. The gluino shift is field independent in $\lambda$,
and the full original octet frame has no moving basis term.

Act on the total action $-\log W-\lambda^TM_m\lambda/2$, always
interpreting logarithmic derivatives after multiplication by $W$.
The gauge contribution is $-\sum v_e^a X_{e,a}\log W$.
The fermion contribution is
$-(Q_\xi\lambda)^TM_m\lambda-\tfrac12\sum v_e^a\lambda^TC
(X_{e,a}D_m)\lambda$ by the odd product rule, moving $v$ to the left.
Using $(G^a)^TC=-CG^a$ and symmetry of $C\gamma_\mu$, group endpoints.
The linear terms are exactly $g^{-1}\sum\xi^TC$ times the first
two terms of (1). Thus
\[
 Q_\xi S_{\rm total}=g^{-1}\sum_x\xi_x^TC(\partial_\mu S_\mu+B)(x),
\quad
 B=-R+2mG^a\lambda^a+G^a([2(1-m)D-K]\lambda)^a
 -\tfrac{g^2}4\sum_{\mu,a}\gamma_\mu\lambda_x^a
 [\lambda^T C(\mathcal X_\mu^a D_m)\lambda].
\]
The last derivative is that of the full sign. No pointwise Fierz
reduction removes it. Divergence-free substitution and signed summation
by parts yield the exact identity
\[
 -\sum_{x,\mu}(\partial_\mu\xi_x)^TC\langle S_\mu(x)O\rangle
 =g\langle Q_\xi O\rangle-\sum_x\xi_x^TC\langle B(x)O\rangle .
\]
Vary each gauge scalar and row by $\sum v_e^a X_{e,a}$, each row word
by replacing its $j$th slot by
$(Q_\xi F_j)\lambda+F_j Q_\xi\lambda$ with sign $(-1)^{j-1}$.
Odd external tags also count in that sign. All contact multipliers
are differentiated by the same rule. This handles arbitrary finite
smooth insertions. Using representatives constant inside a fundamental
box retains the seam differences on all four axes. Finite §6 justifies
the change through the collar boundary. At $\beta=0$ divide the
identity by $g^2$ first and use $g^{-2}=\beta/6$ and $Q_\xi/g$.
The force then appears through $W E/g^2=\mathcal X W/2$ with a
continuous endpoint. The separated form of (1) there uses the
cancellation of the two opposite force terms before taking that limit.
This finite identity retains the defect and makes no restoration claim.
