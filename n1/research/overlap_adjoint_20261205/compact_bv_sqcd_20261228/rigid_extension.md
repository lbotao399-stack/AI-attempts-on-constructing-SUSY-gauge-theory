# How the global SUSY ghost transforms under R

The rigid ghost is a spinor. Assigning it zero R charge leaves a mixed failure of the classical master equation even on a smooth continuum vector multiplet. We fix its transformation, give the corresponding finite-cutoff formula on the doubled coordinates, and explain how the remaining mixed terms can be read on sources. All signs use [BV (1)–(2)](bv.md#1-conventions-density-and-gauge-sector).

## 1. Continuum semidirect product

Write $R$ for an even generator as in [Axial Ward (1)](axial_ward.md#1-one-generator-and-its-localization). Use ordinary undoubled continuum spin columns in [Matter (2)](matter_bv.md#1-fields-and-coefficients). The matrix on a gluino is $i q_\lambda\Gamma$, on a quark $V+A\Gamma$, and on $u_\sigma$ it is $V+\sigma(A+i q_\lambda I)$. Then
$$
      [R,Q_z]=Q_{-i q_\lambda\Gamma z},\qquad [R,\partial_\mu]=0.              \tag{1}
$$
For the gauge potential use $\Gamma^T C=C\Gamma$ and $\gamma_\mu\Gamma=-\Gamma\gamma_\mu$. The curvature and moment are invariant, and $\gamma(F)$ commutes with $\Gamma$, which gives the gluino row. For $u_\sigma$, the difference of quark and scalar charges is $-i\sigma q_\lambda$. In the derivative part of the quark row the same computation with $P_\sigma\gamma_\mu$ gives $+i\sigma q_\lambda$ on that term. For the gradient term use (1) of Axial Ward differentiated once:
$$
                 R w_{-\sigma}=(V+\sigma A-i\sigma q_\lambda I)w_{-\sigma}.
$$
This gives $-i\sigma q_\lambda$ on the term with $z_\sigma$. These are exactly the components of the right hand side of (1).

Let $r$ be the odd scalar character of [Flavor BV (1)](flavor_bv.md#1-rigid-ghosts-and-the-open-square), so the gluino matrix is $i r\Gamma$. With ordinary translations and the gauge ghost of [Matter (5)](matter_bv.md#3-on-shell-square-and-the-classical-bv-equation) take
$$
               s z=i r\Gamma z,\qquad
               s\tau^\mu=2z^TC\gamma_\mu z .                                 \tag{2}
$$
In components the two Weyl ghosts have opposite charges. $s^2 z=0$ since $sr=r^2=0$ and $s^2\tau=0$ by the two spin identities above. The extra term in $s c$ proportional to $(z^T C\gamma_\mu z)A_\mu$ is invariant. Acting on a field, the term from $s z$ in $sQ_z$ cancels (1) with the flavor ghost placed on the left. Reversing the sign in (2) would double this term. For example its coefficient on the gauge potential would be $-2 i r g(\Gamma z)^TC\gamma_\mu\lambda$.

The same equations give covariance of the quadratic antifields. For the gluino,
$$
          s_F M_\lambda=i r(\Gamma M_\lambda+M_\lambda\Gamma^T),
$$
by $M_\lambda=4(\Gamma z)(\Gamma z)^T$ and (2). For the quark $s_F M_\psi=0$ since its two $z$ factors have opposite chirality. On the field-index side $v^T=-v$ and $\Gamma M_\psi+M_\psi\Gamma^T=0$ give exactly the same zero. Thus the classical master action of Matter extended by the ordinary flavor lift, (1) of Flavor BV on its ghosts and the additional term $z^{*T} i r\Gamma z$ solves the full classical master equation. The nontrivial open square in this continuum statement is the supersymmetry equation row of Matter. No continuum BV Laplacian or cancellation of a quantum anomaly is implicit.

## 2. Exact mixed term on the actual finite integral

Keep all cutoff coordinates and the fixed prescription $QX=P_\tau X=0$ in [Matter section 4](matter_bv.md#4-pullback-to-the-interacting-lattice). The following also applies to the independent profiles of [Profiles](profiles_bv.md), in which case (2) acts separately at every site with the **same** flavor character $r$. Use $H_g$ for the gauge lift, $H_S$ for the supersymmetry and translation lift **without gauge terms**, with its translation ghost derivative and the symmetric spin matrices $M_S$ of that note. Use $H_F$ for the nongauge part of [Flavor BV (4)](flavor_bv.md#2-exact-weighted-result), with the additional $z^*$ term of section 1. Let $H_S^1,H_F^1$ denote their linear portions, including the corresponding ghost antifields. Pad each spin matrix by zero on unused rows of the doubled coordinates. Put $\theta$ for all doubled-spin antifields. Set
$$
     H=H_g+H_S+H_F,\qquad
                   \mathcal M_S=e^{-H_g-H_S}\Delta(\rho e^{H_g+H_S}).
$$
The actual answer is
$$
   e^{-H}\Delta(\rho e^H)
        =\mathcal M_S-\rho\sum_x \nu_A(x)+\rho\,\mathcal B_{FS},               \tag{3}
$$
where $\nu_A$ uses the **odd** matrices of Flavor BV, and $\mathcal M_S$ is [Profiles (4)](profiles_bv.md#3-weighted-identity-and-consistency) with no flavor ghosts. For an entirely explicit differentiation rule let $s_F$ include (2) on $z$ only, and $s_S$ include $s_S\tau=2z^T C\gamma z$, with the indicated actions on physical fields. Then
$$
 \begin{aligned}
   \mathcal B_{FS}&=(H_F,H_S)\\
     &=-\sum_i q_i^*(s_F s_S+s_S s_F)q^i\\
     &\quad+\tfrac12\theta^T(s_F M_S+s_S M_F)\theta\\
     &\quad-\sum_j\left[
          (\partial_{\Psi_j}^L H_F^1)(M_S\theta)_j
             +(\partial_{\Psi_j}^L H_S^1)(M_F\theta)_j\right] .              \tag{4}
 \end{aligned}
$$
Use left differentiation, including any odd ghost preceding a field. The first sum has zero ghost components. In $s_F M_S$ only (2) enters and $s_S M_F=-J a^2(s_S D^\dagger) C^{-1}J^T$ in each doubled block. For link variation the polar sign derivative is exactly [Ward (16)](../ward20_current_and_defect.md), with the actual color representation. In the last line the derivatives include the link and scalar **antifield** terms of $H_S^1$ whenever their coefficients use a principal spinor.

To prove (3) expand the second-order product formula. Gauge brackets with both lifts are zero by equivariance. The extra $z^*$ term has divergence $i r\operatorname{tr}\Gamma=0$ per profile, and its square and the flavor ghost contribution to its square vanish by (2). Both quadratic terms involve only spin antifields and coefficients independent of spin coordinates, so their mutual bracket is zero. The linear bracket is the polarized (2) of BV. In the two remaining brackets the field lifts differentiate coefficients by $s_F,s_S$ and act on $\theta_j$ by $-\partial_{\Psi_j}^L H^1$. This gives (4) with the displayed signs. All coefficients are defined on the same gauge support and with the same collar convention as the rest of the master row. The weighted consistency equation follows by applying $\Delta$ again. If the charge test of Winding holds, the entire integrated density trace in (3) is zero configuration by configuration.

## 3. A genuine mixed contact

Write $\omega$ for a single odd R ghost with $r=\omega$ and define $Y_\eta=X_\eta-D_\eta\eta$. On the unsummed columns the difference between the axial part of (2) of Axial Ward and the ordinary action is $A_\eta\Gamma Y_\eta$. For example for $q_\lambda=1$ the $z\omega$ coefficient of the first row inside the sum in (4), **before** its overall minus and with $\omega$ on the left, is
$$
  (s_F s_S+s_S s_F)U_{xy}\big|_{z\omega}
      =\frac{i g\omega}{2}
          \left[(z_x^TC\gamma_\mu\Gamma Y_{\lambda,x}^a)T_a U_{xy}
               +U_{xy}(z_y^TC\gamma_\mu\Gamma Y_{\lambda,y}^a)T_a\right].
                                                                            \tag{5}
$$
Here the ordinary part cancels by (2), which leaves the displayed correction in $s_F\lambda$. On $u_\sigma$ the corresponding expression is $b_\sigma z^T C P_\sigma A_\psi\Gamma Y_\psi$ with the odd coefficient placed on the left. The same derivative rule in (4) on $\Psi$ keeps the link response of $D$ and the variation of the independent algebraic copy. In particular (5) has a nonzero coefficient of $X_{\lambda,x}$ already at trivial links for a nontrivial gauge algebra. A zero field-independent anomaly is insufficient to set (4) to zero.

There are **two different** difference combinations in this computation. $X-D\eta$ occurs in (5), whereas $X+D\eta$ is an equation in [Flavor BV (3)](flavor_bv.md#1-rigid-ghosts-and-the-open-square). Identifying them would incorrectly eliminate a link-antifield contact. The finite result is (3), with (4) as one of the source tests needed for a joint interacting limit. In the undoubled classical theory one uses section 1 directly. Setting the lattice auxiliaries to zero inside a weighted correlation would not implement that passage.
