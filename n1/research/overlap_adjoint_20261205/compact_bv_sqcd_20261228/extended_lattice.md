# Extended BV on compact links

Apply the sixteen-component commuting spinor of [Clifford](extended_clifford.md) directly to the compact lattice integral. This note is a prescription for its **entire weighted defect**, including the gauge-ghost row. It works with one adjoint and the eight-component restriction too. The distinction between a classical limiting symbol, a raw Ward identity and a quantum master equation is essential here.

## 1. The actual finite variables

Take the sign-kernel action of [Regulator](regulator.md) on three real adjoint modules with the coefficients of [Classical (2)](extended_classical.md), $y_\pm=g/\sqrt2$, $g>0$, all four AP spin cuts, probability Haar and the actual confining mass or [scalar pin](higgs_reduction.md). The adjoint group representation exists for every compact global form. One can also use the full filtered cubic prescription of [Cubic reduction](higgs_cubic.md), with its own variation. Use the four canonical principal spinors $\Psi=(\lambda,\psi_i)/\sqrt2$ and the six internal scalar coordinates $X_I$ of Clifford section 1. Independent algebraic spinors are denoted by $\chi$. Keep the original constant Jacobian in changing spinor units. All algebraic identities below are on undivided weights. Division is used only when the empty integral is nonzero.

On a link $e=(x,y)$ with $y=x+\hat\mu$ use the actual $U_e$. Define
$$
 \begin{split}
  F_{\mu\nu,x}&=g^{-1} F^{\rm clover}_{\mu\nu,x},\\
  F_{\mu I,x}&=(\nabla^c_\mu X_I)_x,\quad
  F_{IJ,x}=g[X_{I,x},X_{J,x}],\qquad F_{BA}=-F_{AB},
 \end{split}                                                       \tag{1}
$$
where the clover is the compact Lie projection of [BV section 1](bv.md). The central difference is the forward transported neighbor minus the backward transported neighbor, divided by two, with AP signs on spinors. The index placements in (1) use the ten-dimensional notation of Clifford, with spacetime derivatives only along the four actual axes.

Use one commuting spinor $z_x$ of ghost number one per site for local tests, or one such ghost $z$ on a fundamental box with signed continuation. Write $T_{A,x},V_x^A,M_x$ for (2) of Clifford at that spinor and $\ell_{A,x}=T_{A,x}\Psi_x$ in the Lie algebra. The four odd translations $\tau_x^\nu$ are periodic. In the rigid test take just four of them. Use an odd gauge algebra ghost $c_x$ at every site. The physical part of the odd field is $s_g+Q+P_\tau$, with $s_g$ the usual site gauge rotation and
$$
 \begin{aligned}
 Q U_e&=\tfrac g2(\ell_{\mu,x} U_e+U_e\ell_{\mu,y}),&
 P_\tau U_e&=\tfrac g2(\tau_x^\nu F_{\nu\mu,x} U_e+
                                      \tau_y^\nu U_e F_{\nu\mu,y}),\\
 Q X_{I,x}&=\ell_{I,x},&
 P_\tau X_{I,x}&=\tau_x^\nu(\nabla^c_\nu X_I)_x,\\
 Q\Psi_x&=\tfrac12 t^{AB} z_x F_{AB,x},&
 P_\tau\Psi_x&=\tau_x^\nu(\nabla^c_\nu\Psi)_x,\\
 Q\chi_x&=P_\tau\chi_x=0 .
 \end{aligned}                                                     \tag{2}
$$
Use the global coupling in all three adjoint directions and in the Lie bracket terms of (1). The ghost part is
$$
 \begin{aligned}
   s z_x&=0,\qquad s\tau_x^\mu=V_x^\mu,\\
   s c_x&=c_x^2+k_x,\qquad
   k_x=g V_x^I X_{I,x}+g\tau_x^\mu\ell_{\mu,x}
                         -\tfrac g2\tau_x^\mu\tau_x^\nu F_{\mu\nu,x}.
 \end{aligned}                                                     \tag{3}
$$
These coefficients are dimensionless lattice coordinates. There is no logarithm of a link. Only products of two spin sections at the same point in $\ell$ or $V$ are automatically periodic. A central difference involving a spinor alone requires the full sign.

## 2. All source coefficients of the master defect

Introduce canonical antifields with the convention of [BV (1)](bv.md), including $c^*$ and the rigid ghost sources. Write $\theta$ for the antifields of the canonical $\Psi$. Set
$$
        H_1=\sum_i(-1)^{p_i}q_i^*s q^i,\quad
        H_2=\tfrac12\sum_x \theta_x^T M_x\theta_x,\quad H=H_1+H_2 ,
$$
with the color identity contracted. Use the reference divergence $\Delta$ including the link-chart Haar density. Write $P_{\nu,x}$ for the coefficient of $\tau_x^\nu$ in (2), and $D_{\nu,x}$ for exactly [Profiles (2)](profiles_bv.md). In that formula $gF$ is the same unscaled clover. Let $N_{\nu;xy}$ denote the spin-blind signed central hopping block on the adjoint. For the chosen physical density $\rho$ one has
$$
 \begin{split}
  e^{-H}\Delta(\rho e^H)
       ={}& Q\rho+\sum_{x,\nu}\tau_x^\nu (P_{\nu,x}+D_{\nu,x})\rho
                  -\rho\sum_i q_i^*s^2q^i
                  -\sum_x\theta_x^T M_x\partial_{\Psi_x}^L\rho
                  +B_2\rho,\\
  B_2={}&-\tfrac12\sum_{\nu,x,y}
          \theta_x^T N_{\nu;xy}(\tau_x^\nu M_y-\tau_y^\nu M_x)\theta_y .
 \end{split}                                                       \tag{4}
$$
The full expression multiplied back by $e^H$ is $\Delta$-closed. For constant-box ghosts the translation divergence sums to zero and $B_2=0$. These cancellations do not hold for arbitrary profiles.

Indeed the $Q$ self-derivatives vanish, the link variations use left and right invariant rotations, and the new part $k$ in (3) is independent of its gauge ghost. The gauge differential retains its zero trace by unimodularity. The only residual divergence is the clover divergence, since the signed central differences have no diagonal. In $(H_1,H_2)$ the new $\Psi$ derivative of $sc$ is proportional to a row $T_{\mu,x}$, so dies against $M_x$ by Clifford (4). The same applies to $Q$ on the link and scalar. The $Q\Psi$ variation contains no $\Psi$. Gauge terms cancel by invariance and the translation difference gives the indicated symmetrized $B_2$. This proves (4) by the BV product identity, since $s z=0$ and $\Delta H_2=(H_2,H_2)=0$.

In $Q\rho$ differentiate the actual gauge weight, every scalar term including the superpotential and pin, the two spin-kinetic arguments and **the kernel itself**, as well as the full Yukawa and Hessian with their independent spinors. With (3) of Reduction also differentiate the matrix function in the filter. The force on $\Psi$ is for canonical spinor coordinates. For example the kinetic part alone gives $2CD\Psi$, not $CD\Psi$. At the collar retain the weighted product. [Centered BV section 6](centered_bv.md) gives the smooth extension of the needed gauge terms. The same algebra applies to the finite-layer density, with the layer fields treated as additional independent $\chi$ for (2) and transformed in the gauge representation. Its force uses the actual local layer kinetic term. A change of bare action changes $\rho$ in (4).

## 3. Computing the square without a gauge choice

Let $s_0=Q+P_\tau+V^\nu\partial^L_{\tau^\nu}$ with site sums for local profiles. Use graded brackets on fields. At every ghost order required by (4), the physical square is
$$
   s^2 f=Q^2 f+P_{V^{\rm space}} f+
        \sum_A \tau_A[P_A,Q]f
        +\tfrac12\sum_{A,B}\tau_A\tau_B[P_A,P_B]f+\delta_k f .      \tag{5}
$$
Only in the sums of (5), $A,B$ index spacetime translation slots $(x,\nu)$. Here $P_{V^{\rm space}}$ uses all four spacetime components $V^\nu$. The last term is the gauge action with the even parameter $k$ in (3). Equivariance cancels the terms involving $c$. On $\chi$ this gives just $\delta_k\chi$. On the ghost sector $s^2 z=s^2\tau=0$, and
$$
 \begin{split}
 s^2 c_x=s_0 k_x
 =-\tfrac g2\tau_x^\mu\tau_x^\nu\big[&
    (Q+P_\tau)F_{\mu\nu,x}\\
    &-T_{\nu,x}(\nabla^c_\mu\Psi)_x
      +T_{\mu,x}(\nabla^c_\nu\Psi)_x\big].                         \tag{6}
 \end{split}
$$
For this identity $[k,c]$ from $s(c^2)$ cancels the gauge variation of $k$. The constant part of $s_0 k$ is $gV^A\ell_A=0$. The identity
$$
                  Q\ell_{A,x}=-V_x^B F_{BA,x}
$$
from Clifford (4) cancels the coefficients of one $\tau$ against the variation of the internal scalars and of the two translations in (3). The remaining terms give (6) with the shown **output-site** spin coefficients. All clover variations act on the actual four oriented leaves, differentiating inverses by $s(U^{-1})=-U^{-1}(s U)U^{-1}$. The $c^*$ coefficient of (4) cannot in general be dropped.

## 4. Two spin ghosts

At zero translation ghosts put $\Lambda_x=V_x^I X_{I,x}$. For the principal physical fields the vector inside the negative linear-antifield term, including the equation in (4), is as follows in weighted notation:
$$
 \begin{aligned}
 R X_{I,x}&=0,\\
 R U_e&=\tfrac{g^2}4(U_e\ell_{\mu,y}^2-\ell_{\mu,x}^2 U_e)
              +g(\Lambda_x U_e-U_e\Lambda_y)\\
      &\qquad+\tfrac g2\left[V_x^I(\nabla^c_\mu X_I)_x U_e
                                   +U_e V_y^I(\nabla^c_\mu X_I)_y\right],\\
 \rho\,R\Psi_x
      &=\rho\left[\tfrac12 t^{AB}z_x Q F_{AB,x}
                  +V_x^\mu(\nabla^c_\mu\Psi)_x+g[\Lambda_x,\Psi_x]\right]
                                     +M_x\partial^L_{\Psi_x}\rho .  \tag{7}
 \end{aligned}
$$
The algebraic spinor still has $R\chi_x=g[\Lambda_x,\chi_x]$. Its kinetic measure is invariant under this rotation. The scalar cancellation uses the last term in (5), including the commutator in $F_{JI}$. On the link the two mixed products of the endpoint letters cancel by the odd sign and the two $Q\ell_\mu$ give the displayed derivative after the spacetime cancellation. In $Q F_{\mu I}$ retain the variation of the transports in the central difference and the terms from $Q X_I$ at the actual neighbors. Vary both entries of $F_{IJ}$. Formula (7) is valid without a polar-sign inverse of any spin equation.

For a rigid bilinear $V^I$, put $\mathcal T$ for one forward covariant transport along the link axis on periodic scalars. Multiplying the last two terms of $R U_e$ on the right by $U_e^{-1}$ gives the exact identity
$$
      g\left[1-\mathcal T+
                 \tfrac14(1+\mathcal T)(\mathcal T-\mathcal T^{-1})\right]\Lambda
                      =\tfrac g4\mathcal T^{-1}(\mathcal T-1)^3\Lambda .
                                                                    \tag{8}
$$
Thus on a smooth background these terms are third differences. With a local spin profile moving the multiplication by $V^I$ through the difference would lose terms. For the first ghost alone the internal terms vanish and the link obstruction of [BV (12)](bv.md) is still present. This is one immediate reason the finite equation is a defect equation.

At the smooth symbol, with $U$ the transport of $g A$, $X^{\rm lat}=aX$, $\Psi^{\rm lat}=a^{3/2}\Psi$, $z^{\rm lat}=a^{-1/2}z$ and $\tau^{\rm lat}=a^{-1}\tau$, the principal field and ghost **table** limits to (9) of Classical. For example the two endpoint terms in (8) after cancellation are $O(a^3)$ in the link velocity for smooth constant-profile data, while the retained gauge rotation is of order $a$. This does not remove lattice contact terms in actual correlations. The classical master action requires the classical kinetic symbols and the unmodified interaction there. The integral with a scalar pin or changed high-field column has its own additional breaking.

## 5. Which theory is tested

With one adjoint use the closed eight-component truncation of Classical section 4. With three use all sixteen components. The formal extension in (4) makes the SUSY square and the projected gauge rotation testable on the same ungauge-fixed compact integral. It does not establish equality of a quantum coupling to (2) of Classical or vanishing of any required renormalized breaking. For free Cartan limits see [extended abelian charges](extended_abelian.md). The [stencil checks](check_extended_lattice.py) test (6)–(8), including independent profiles and noncommuting transports.
