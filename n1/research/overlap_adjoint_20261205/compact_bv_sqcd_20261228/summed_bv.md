# Compact chiral BV on the measured fields, with the original sources

Take the actual doubled lattice density of [Summed density (1)](summed_density.md). Keep the ordinary product and the ordinary second-order BV operator on the remaining coordinates. We give a compact chiral source law with the same index, exact mixed covariance with the global supersymmetry ghost, and an explicit comparison to the **original principal-spinor** master defect. The comparison is required even in the pure theory. All equations below are weighted and apply across zeros of both fermion determinants and the gauge collar.

## 1. Fields and the compact symmetry

Use the conventions of [BV (1)–(3)](bv.md), [Matter](matter_bv.md), [Profiles](profiles_bv.md) and [Rigid extension](rigid_extension.md). Put
$$
            \rho_\Sigma=W_g e^{-S_s}\,e^{Y(L)}\mathcal B_D(L).
$$
The independent fields are the same compact links, scalars and the odd $L_\lambda,L_\psi$ only, with the ordinary cotangent sources. On a pure gluino use the independent normalized $X$ before eliminating as in Summed density. The ghosts include the site gauge ghost, the flavor ghosts of [Flavor BV (1)](flavor_bv.md) with any R character $i r$, the actual commuting spinor $z$ of ghost number one and odd translations $\tau$, with all their antifields. Use the same AP lifts on the fundamental box. Independent prescribed ghost profiles work as in Profiles. The flavor ghosts are global.

Write $\Delta_\Sigma$ for the weighted-reference divergence (1) of BV on these coordinates with the product Haar and coordinate reference, with **no** $\rho_\Sigma$ inside the operator. Let $H_g,H_F$ be the linear cotangent lifts as in (2) of BV with
$$
         s_F L_\eta=R_\eta L_\eta,\quad
         R_\eta=v_\eta+a_\eta\Gamma,\qquad
              s_F z=i r\Gamma z,\qquad s_F\tau=0                  \tag{1}
$$
and the scalar and ghost rows of Flavor BV. Here $(v_\lambda,a_\lambda)=(0,i r)$ and the matter matrices are the stated skew and symmetric parts. The scalar generator is $v+a+i r$ on the positive fields; keep the superpotential and mass preservation conditions of [Axial Ward (1)](axial_ward.md). The linear row (1) integrates to $P_+ U+P_-\bar U$ for the positive-chirality unitary matrix $U$. This includes an ordinary circle for the gluino. There is no spin quadratic term in $H_F$ on these variables.

For the original action introduce cotangent coordinates $(\eta,L;\varpi,\theta)$ by
$$
        L=\eta+X,\qquad \eta^*_{\rm old}=\varpi+\theta,\qquad
                                      X^*_{\rm old}=\theta .
$$
Then $\Delta_{\rm full}=\Delta_\Sigma-\partial_\eta^L\cdot\partial_\varpi$, with the other variables unchanged. Define $\Pi f=\int d\eta\, f|_{\varpi=0}$. All eliminated dimensions are even. Berezin integration by parts gives the exact chain identity
$$
                        \Pi\Delta_{\rm full}=\Delta_\Sigma\Pi .       \tag{2}
$$
This holds also on source products, including the terms in which $\partial_\varpi$ hits a source before restriction. For separate eliminated antifield coefficients first mark them by differentiation and use (2) on the marked expressions, retaining the usual graded derivative order.

At $\varpi=0$ all gauge and flavor spin lifts reduce to the lifts on $L$. The quadratic flavor term vanishes since $J^T\theta_{\rm old}=0$ for $J=(1,-1)^T$ in slot notation. Applying (2) to [Flavor BV (5)](flavor_bv.md) yields
$$
      \Delta_\Sigma(\rho_\Sigma e^{H_g+H_F})
           =-\mathcal A\,\rho_\Sigma e^{H_g+H_F},\qquad
           \mathcal A=\sum_\eta\operatorname{Tr}
                                 (a_\eta\Gamma(1-D_\eta)).          \tag{3}
$$
Equivalently the trace of $R_\eta$ on the summed odd coordinate itself is zero, while the coefficient of $\mathcal B_D$ transforms with the anomaly. For example under a constant gluino angle $\alpha$, $\mathcal B_D(e^{i\alpha\Gamma}L)=e^{-i\alpha\nu}\mathcal B_D(L)$. This follows by integration of (3) or by (1) of Summed density with the original kinetic lift. It remains true when the constant term of $\mathcal B_D$ vanishes. The compactness obstruction of [Compact flavor section 3](compact_flavor.md#3-what-fails-for-one-real-adjoint) concerned a linear action preserving the original full Gaussian before this integration.

## 2. A summed supersymmetry source

Define $H_S^\Sigma$ by the finite SUSY and translation rules of [Matter section 4](matter_bv.md#4-pullback-to-the-interacting-lattice) and [Profiles (1)](profiles_bv.md). Replace the principal spinors in the link and scalar rows and in the spin translations by $L$. Give $L$ the stated $Q\eta$ spin shift, and use $\theta$ in the same quadratic spin term, with the full Hessians $4(\Gamma z)(\Gamma z)^T$ on the gluino and $-8(z_+z_-^T+z_-z_+^T)$ on matter. Include $s_S\tau^\mu=2z^TC\gamma_\mu z$ and its dual term. Keep all clover, link endpoint and sign prescriptions. This is a specified measured-field source. Its comparison to the initial one follows in section 3.

One has
$$
               (H_g,H_S^\Sigma)=(H_F,H_S^\Sigma)=0.               \tag{4}
$$
Gauge covariance gives the first equality. For the second, the linear rows are precisely the component calculation of [Rigid extension (1)–(2)](rigid_extension.md), now with (1) on **all** spin entries in the table. A global rotation commutes with the signed transport and finite differences, and the two terms on a link transform separately. The variation of $z$ cancels the gluino and R phases in the linear rows. The flavor part of the spin matrices cancels by skew transpose for $v$ and opposite chirality for the two $a$ entries in the matter Hessian. The R variation of $z$ gives the remaining two index rotations of the gluino Hessian. These are the exact identities of Rigid extension on the finite lattice since no Leibniz rule for the lattice differences on fields has been used. In particular the derivative of an overlap sign is absent from the flavor action on $L$. Its link variation in the **density** is still required.

Put $\Omega_\Sigma=\rho_\Sigma e^{H_g+H_F+H_S^\Sigma}$. Then
$$
 \boxed{\displaystyle
     \Delta_\Sigma\Omega_\Sigma
       =e^{H_F}\Delta_\Sigma(\rho_\Sigma e^{H_g+H_S^\Sigma})
                                                   -\mathcal A\Omega_\Sigma .}
                                                                    \tag{5}
$$
Indeed the product formula, (3) and (4) give this identity without division. In the anomaly-free case the only violation is the transported SUSY and translation defect. It has the exact weighted consistency equation by $\Delta_\Sigma^2=0$. In its one-spinor-ghost component the derivatives of $\mathcal B_D$ are (5) of Summed density for links and ordinary left derivatives in $L$. The complete formula can be computed by the second-order operator in (5) before any source is set to zero. There is no use of $\log\mathcal B_D$.

## 3. Original principal rows and the compulsory correction

Let $\Omega_{\rm full}$ be the original doubled density with the **original** gauge, flavor, SUSY and translation lifts in [Rigid extension (3)–(4)](rigid_extension.md). The auxiliary has $Q X=P_\tau X=0$ in that choice. First use the open flavor prescription of Flavor BV. Let $\ell$ be the odd coefficient column defined by the following linear identity at $\varpi=0$:
$$
      H_{\rm full}\big|_{\varpi=0}
            =H_\Sigma+\ell^T(\eta-L),\qquad
                       H_\Sigma=H_g+H_F+H_S^\Sigma.              \tag{6}
$$
This determines $\ell$ with the spin coordinates placed on the **right**. More explicitly $\ell^T f$ comprises only the link terms $U^*Q_zU$ evaluated with spinor $f_\lambda$ at both endpoints, the scalar terms $\sum u_\sigma^* b_\sigma z^T C P_\sigma f_\psi$, and the spin translation terms $-\sum\theta^T\tau^\nu \nabla_\nu^c f$. Use the gauge cotangent pairing and the local profile versions as appropriate. It contains no $\eta,L$ and no flavor ghosts. In particular the terms with the derivative of $\tau$, the curvature, the potential gradient and the open square require no substitution. The compact flavor alternative with the covariantly transformed SUSY source gives the same restriction since the shear in [Compact flavor (4)](compact_flavor.md) vanishes there, together with its field and ghost-antifield shifts.

For a test of $L$ write $T_\ell f(L)=f(L-C^{-1}\ell)$ with other variables fixed and put $P=e^{Y(L)+H_\Sigma}$. Define the linear operator
$$
       \mathcal C_\ell
          =e^{-\ell^T C^{-1}\ell/2}\,P\,T_\ell\,P^{-1}.             \tag{7}
$$
The inverse of $P$ here is the exponential of minus the indicated polynomial, independent of $W_g,e^{-S_s}$ and $\mathcal B_D$. The operator is an invertible translation with a polynomial or formal multiplier. It is the identity at $\ell=0$. The exact readout and master equation are
$$
 \boxed{\begin{aligned}
             \Pi\Omega_{\rm full}&=\mathcal C_\ell\Omega_\Sigma,\\
       \Pi\Delta_{\rm full}\Omega_{\rm full}
         &=\mathcal C_\ell\,\Delta_\Sigma\Omega_\Sigma+
                                [\Delta_\Sigma,\mathcal C_\ell]\Omega_\Sigma .
       \end{aligned}}                                             \tag{8}
$$
Indeed apply (3) of Summed density to (6), then (2). This identifies the entire correction, including terms from the link, ghost and antifield dependence of $\ell$. A bracket calculation on the summed row alone would miss the commutator in (8). There is no assertion that (7) preserves products or is a BV canonical transformation.

For independent physical sources $j^T\eta+b^T X$ the first line becomes explicitly
$$
  W_g e^{-S_s}P\,
       e^{j^T L-(\ell+j-b)^T C^{-1}(\ell+j-b)/2}
                       \mathcal B_D(L-C^{-1}(\ell+j-b)).           \tag{9}
$$
Use (2) on the source-bearing density for the second line. Derivatives of this expression in $j,b$ give all the ordered principal and auxiliary insertions, including their cross contacts with $\ell$. More general products with link-dependent tests and antifields can be marked **inside** (2), with the derivatives of all factors. Equation (9) is a finite polynomial identity, including when the fiber integral of the empty insertion vanishes.

## 4. Tracking one mixed contact at all ranks

There is a simple way to see explicitly why (8) differs from (5). Denote by $\mathscr R=(H_F,-)$ the odd cotangent derivation on the summed space. It preserves $P$ and the bosonic weight, has vanishing reference divergence on this space, and $\mathscr R\Omega_\Sigma=-\mathcal A\Omega_\Sigma$. By (4) the coefficient of each spinor in $\ell^T L$ transforms as $\mathscr R\ell=-R^T\ell$ with the odd generator placed on the left. In fact the link and scalar antifield terms are separately invariant, as is the translated spin term. Suppress the direct sum in $R=v+a\Gamma$, put $d=-C^{-1}\ell$ and $e=-\ell^T C^{-1}\ell/2$. Since $C$ commutes with the spin charge, $\mathscr R d=-R^T d$. The ordinary chain rule for the even substitution $T_\ell$ therefore gives
$$
 \begin{split}
    [\mathscr R,T_\ell]f
               &=-2(a\Gamma d)_i\, T_\ell(\partial_i^L f),\\
    [\mathscr R,\mathcal C_\ell]f
               &=e^{e}P\Big[(\mathscr R e)T_\ell
                         -2(a\Gamma d)_i T_\ell\partial_i^L\Big]P^{-1} f .
 \end{split}                                                       \tag{10}
$$
For example on $L$ the first difference is $\mathscr R d-R d$; on the other base and dual coordinates the only possible issue is an $L$-dependent transformation. The spin *antifield* transformation is independent of $L$. The **flavor ghost antifield** transformation, however, contains the derivative of $-\theta^T R L$. Accordingly (10) is used on functions **independent of flavor ghost antifields** inside the commutator of $\mathscr R$ with $T_\ell$. It applies in the second line whenever $P^{-1} f$ has this property, in particular for $\Omega_\Sigma$. For arbitrary antifield tests use the full rule
$$
      [\mathscr R,T_\ell]f
        =\sum_i\big(\mathscr R(T_\ell q^i)-T_\ell(\mathscr R q^i)\big)
                                    T_\ell(\partial_i^L f)
$$
on all base and dual coordinates $q^i$. The extra row differentiates the stated spin-antifield term with respect to the chosen flavor ghost and takes the difference at $L$ and $L+d$.

Consequently $(\mathscr R+\mathcal A)\Pi\Omega_{\rm full}$ has a term linear in $\ell$ proportional to $-2(a\Gamma d)_i\partial_i\mathcal B_D$, and a scalar quadratic contact from $\mathscr R e$, as well as their higher translates. In the pure case the first term is the integrated form of the unsummed $Y_\lambda=X_\lambda-D\lambda$ correction of [Rigid extension (5)](rigid_extension.md). Indeed (2) and (4) of Summed density give
$$
          \int d\eta\,(X-D\eta)e^S
               = L\mathcal B_D-(1+D)O\mathcal B_D
               = -2 C^{-1}\partial\,\mathcal B_D.                 \tag{11}
$$
This relation is an equality of odd densities, with the indicated position of the row. Moving it through an odd external coefficient incurs the exterior sign. With further insertions the full (9) gives the additional contacts. The derivative in (11) can act nontrivially on a complementary top form even when its scalar projection vanishes.

These identities give a finite compact action on the measured fields with all source information retained as coefficients. They isolate a specific transformation of tests and a separate commutator bound one would need to transfer any estimate from the measured scheme to principal sources. They do not give a cutoff-independent limit of those commutators. [Checks](check_summed_bv.py) exercise the substitution, the mixed row and the BV pushforward with an eliminated antifield.
