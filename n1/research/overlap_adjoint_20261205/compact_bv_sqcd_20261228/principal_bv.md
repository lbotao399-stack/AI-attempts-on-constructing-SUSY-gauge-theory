# An unpinned BV limit over the principal moduli

This gives a finite-cutoff source construction above the whole principal quotient of [Principal orbits](principal_orbits.md). It works with the original vertex and with [Principal filter (1)–(2)](principal_filter.md). We keep the **original principal fields** in the SUSY transformations and take the actual ghost and antifield pushforward, so the split covariance of [Two spinors (2)](principal_spinors.md) occurs. The unbroken gauge factor can be nonabelian. All claims are at fixed coupling and lattice until [the separate limit of physical tests](principal_continuum.md).

## 1. Residual fields and density

Write $s=t^{-1/2}$, use $q$ for the complex scalar representative and $z$ for the commuting SUSY ghost. Work over a relatively compact chart of $\mathcal M_*=\mathcal C_*/G$, with the section $q$ and normal frame $U$ of Two spinors. The full stabilizer of $q$ is the constant subgroup $H$. Choose a reference site $0$ and let $v_0=0$. The residual fields, besides the moduli, are

* $H$ links $h$, unbroken principal gluino and its algebraic partner, with the restricted regulator and its ordinary gauge ghosts,
* $m$ complex neutral site fields $v_x$ relative to $v_0$, and $m$ independent four-spin pairs $(p,\xi)$ as in Two spinors, with **no spinor mode removed**,
* the original commuting and translation ghosts and all the indicated BV dual coordinates.

Call the pure density including the free unbroken algebraic partner $\rho_{H,\rm pure}$. Define
$$
 \begin{array}{c|c}
  \text{vertex}&A(h)\\ \hline
  \text{original}&\widetilde p_{\mathfrak m}(h)^2\\
  \text{Principal filter}&\widetilde p_0^{\,2a_0}
 \end{array}
$$
where $\mathfrak m=\mathfrak g\ominus\mathfrak h$, $a_0=\dim\mathfrak m^H$. Let $\mathcal G_q$ be the **normalized** odd Gaussian on the two projected matter spinors with inverse skew matrix (2) of Two spinors. The output measure, including the modulus, is
$$
 \begin{split}
 \rho_*={}&
 C_{G,H}^{\,V}\,\pi^{-mV} p_0^m\,
    e^{-V\|q\|^2} d{\rm vol}_{\mathcal M_*}\,
        A(h)\rho_{H,\rm pure}\,\mathcal G_q\\
 &\hspace{4mm}\cdot
       \exp\!\left(-\sum_{xy}\|v_y-v_x\|^2\right)
                       \prod_{x\ne0} d^{2m}v_x .                   \tag{1}
 \end{split}
$$
Here $V$ is the site count, $C_{G,H}$ is [Reduction (4)](higgs_reduction.md), $p_0$ is the free AP Pfaffian on one real color and the edge sum is over the four positive directions. Interpret measures and densities in (1) relative to their displayed volumes when applying a BV derivative. Formula (1) integrates to the constants of Principal orbits (4) or Principal filter (4), including on nontrivial components. In particular no gauge-ghost integral is performed.

**Source prescription.** Use $S_*$ built as in [Profiles](profiles_bv.md). The moduli coordinates have zero variation. Use the pure unbroken transformations, including $s_{\rm BV}c_H=c_H^2$, and the original rigid ghost law. For the matter use the free neutral transformations of [Matter (2), (4)](matter_bv.md) with the lattice central derivatives. More explicitly, writing $v_{+,x}=v_x$, $v_{-,x}=\bar v_x$, put
$$
 \begin{split}
 f_{\sigma,x}&= b_\sigma z_x^T C P_\sigma p_x+
                                  \tau_x^\nu\nabla_\nu^c v_{\sigma,x},\\
 s_{\rm BV}v_{\sigma,x}&= f_{\sigma,x}-f_{\sigma,0},\qquad x\ne0,\\
 s_{\rm BV}P_\sigma p_x&=d_\sigma P_\sigma\gamma_\nu z_x\,
                     \nabla_\nu^c v_{\sigma,x}
                            +\tau_x^\nu\nabla_\nu^c P_\sigma p_x,
          \qquad s_{\rm BV}\xi=0 .                                  \tag{2}
 \end{split}
$$
The derivative is periodic for scalars and signed for spinors. Take the original $M_\lambda,M_\psi$ on the principal unbroken gluino and $p$ respectively, including the original quadratic-source signs. In particular the scalar ghost row is a **difference** at the two sites, and the matter quadratic term is not applied to $\ell=p+\xi$ as an additional independent field. The restriction to one constant commuting spinor and the odd translation vector on the fundamental box is made after the profile calculation.

## 2. Projection and theorem

Use smooth cutoffs on the moduli chart, the respective normal tubes and subgroup link tubes. The chart cutoff $\zeta$ has compact support in the chart. The other cutoffs are one on smaller tubes and depend on the relative distances specified below. Denote their product by $\zeta_s$ including $\zeta$. Use $S_G$ from [the finite matter table](matter_bv.md#4-pullback-to-the-interacting-lattice) in the full exponent even on the modified density. Let $\Pi_s$ denote the frame projection in section 3 followed by integration of the heavy coordinates at zero heavy antifields, retaining the actual Jacobians and **without** dividing by a numerical constant. In local charts on the moduli, with all derivatives taken in fixed residual units, the estimates are
$$
 \begin{split}
 t^m\Pi_s(\zeta_s\rho_{G,t}e^{S_G})
       &=\zeta\rho_*e^{S_*}+O_\zeta(s^{-1}),\\
 t^m\Pi_s\Delta_G(\zeta_s\rho_{G,t}e^{S_G})
       &=t^m\Delta_*\Pi_s(\zeta_s\rho_{G,t}e^{S_G})\\
       &=\Delta_*(\zeta\rho_*e^{S_*})+O_\zeta(s^{-1}).              \tag{3}
 \end{split}
$$
Here $\Delta_*$ includes the modulus and its antifields and all residual coordinates. The estimates hold per formal coefficient in the integral norm on the light physical variables including the modulus, with every fixed polynomial weight in $v$ and every fixed number of residual derivatives. They also hold with a smooth residual cochain of polynomial growth and like derivatives multiplied **inside** both projected expressions and on the limit side. The finite equality on the second line uses the full density differential. The assertion does not impose exact SUSY on a regulator. Its consistency is the exact identity $\Delta_*^2=0$. In particular in the original case derivatives of $\widetilde p_{\mathfrak m}^2$ enter the Ward row.

For a chart through $q=0$ when the entire module is fixed by $G$, the construction can instead be made directly with the free neutral variables and no symmetry breaking. For the filter at that point the convergence on compact sets in (3) is asserted on charts **away from the cone origin**. That point has zero mass since $m\ge1$. One uses compact exhaustion for the global normalized tests.

## 3. Actual scalar frames, gauge ghosts and the BV differential

Use an orthonormal real frame $E_q:\mathbb R^k\to T_q$ with $k=\dim\mathfrak m$. It can be obtained by polar normalization of $L_q:X\mapsto Xq$ and intertwines the stabilizer action. At the root take the nearest projection of $\phi_0/s$ to $\mathcal C_*$ in a tube over the compact patch. Its modulus determines the class of $q$ and its orbit coordinate the root frame. At all sites use frames $a_x\in G/H$ so that
$$
 \begin{split}
    \Phi_x=a_x^{-1}\phi_x
       &=s q+U v_x+i E_q b_x/s,\qquad b_x\in\mathbb R^k,\\
    a_x^{-1} U_e^{\,\rm link}a_y&=\exp(X_e/s)h_e,\quad
                       X_e\in\mathfrak m,\quad h_e\in H .           \tag{4}
 \end{split}
$$
For $x\ne0$ use the nearest projection of $\phi_x/s$ to $Gq$. Indeed the real normal at $q$ to this orbit is $N_q\oplus iT_q$. At the root the normal to $\mathcal C_*$ is $iT_q$. These facts give the coordinate diffeomorphisms on the chosen tubes, using local group sections and $H$ identifications. Keep small fixed bounds on $|v|/s,|b|/s^2,|X|/s$ and take smaller bounds for the inner tubes. The moduli section can have a vertical derivative in $T_q$ and need not be horizontal.

Write $n_x$ for coordinates of the group frame near the identity coset, with $a(0)=1$ and $da_0$ the inclusion of $\mathfrak m$. The representatives for this group section can be taken independent of the modulus because the stabilizer is constant. Use the ghost change of [Moving-frame BV (3)](higgs_reduction_bv.md) at each site:
$$
 \alpha_x=s_{\rm BV} n_x,\qquad
 a_x^{-1}c_x a_x-a_x^{-1}s_{\rm BV}a_x=c_{H,x}-\omega_x,\qquad
                     \omega_x\in\mathfrak m.                        \tag{5}
$$
For detail, put $V_0=Q_z+P_\tau$. First vary the root equation in (4). The differential of the nearest projection and the quotient at the root determines $\dot q$, in the chosen section, from $V_0\Phi_0/s$ alone since the class is gauge invariant. Write $\Pi^T_q$ for **real orthogonal projection onto $T_q$**. Differentiate the slice equation $\Pi^T_q(\Phi_x-s q)=0$. The result is
$$
 \begin{split}
 J_x A&=\Pi^T_q(A\Phi_x),\qquad A\in\mathfrak m,\\
 J_x\omega_x
   &=\Pi^T_q(V_0\Phi_x-s\dot q)+
                   d\Pi^T_q[\dot q](\Phi_x-s q).                   \tag{6}
 \end{split}
$$
The $H$ action is tangent to the slice. At the origin of each tube $J_x=s L_q$ and throughout a smaller tube $\|J_x^{-1}\|\le C/s$. This gives a unique $\omega$ independent of $c_H,\alpha$. As in Moving-frame BV, the broken linear part of (5) is invertible, including if the rigid shift depends on the original spinors. The root dependence in (6) does not involve any other gauge ghost.

Perform the cotangent lift of this base change, including the spinor rows to the $\mathfrak h$ and $V_N$ coordinates, completed by orthogonal or chiral-unitary complements. The gauge-frame formulas are
$$
 \begin{split}
 s_{\rm BV} n&=\alpha,\quad
 s_{\rm BV}\alpha=\mathcal F=s_{\rm BV}^2 n,\\
 s_{\rm BV} c_H&=c_H^2+\operatorname{pr}_{\mathfrak h}\omega^2
                -\operatorname{pr}_{\mathfrak h}a^{-1}da(\mathcal F).
 \end{split}                                                       \tag{7}
$$
In fact the square on the original scalar and link fields is independent of the gauge ghost by equivariance, and the square is an even derivation. Thus $\mathcal F$ is independent of $\alpha,c_H$ in frame variables. The transformed physical velocities use $V_0+\delta_{c_H}-\delta_\omega$ and derivatives of their modulus-dependent frames. The quadratic term creates no additional sources on the new gauge ghosts. In (5)–(6) the only derivatives with respect to original principal spinors occur through $V_0\phi_x$ and $V_0\phi_0$. At each of those sites the rows $z_x^T C P_\sigma$ kill $M_{\psi,x}$. The property holds for the real and imaginary components after complexifying the velocity by the two independent Wirtinger rows. Also the light spinor quadratic form is unchanged exactly. For $\psi$ this uses the opposite chiral pairing in $M_\psi$ and $U^\dagger U=1$, without requiring $U^TU=1$.

Now evaluate $n,\alpha,n^*,\alpha^*$ at zero and use the probability orbit constants of the site frames. The $n$ divergence contains $\alpha$ and the $\alpha$ divergence of $\mathcal F$ vanishes. All other projected inputs including inserted residual cochains are independent of $\alpha$ there. The group coordinate volume and the odd frame Jacobian cancel as in [Moving-frame BV section 3](higgs_reduction_bv.md#3-why-the-density-differential-passes-through). The remaining heavy physical coordinates are integrated with their antifields set to zero. Their divergences integrate to zero in the tube charts, including by Berezin differentiation. The residual Jacobian is included inside the remaining differential. This proves the finite chain identity in (3) also for a nontrivial modulus section. In particular at the frame projection the last term of (7) vanishes and $\operatorname{pr}_{\mathfrak h}\omega^2$ remains.

## 4. The limiting source and measure

On compact modulus patches away from the origin use the bounds below with fixed polynomial losses in the variables $X,b,v$ of (4), including every fixed number of residual derivatives. The bond expansion and two moment components are
$$
 \begin{split}
   e^{X/s}h\Phi_y-\Phi_x
     &=L_q X+U(v_y-v_x)+O(s^{-1}),\\
   \mu_{\mathfrak h}(\Phi_x)&=0,\\
   \mu_{\mathfrak m}(\Phi_x)
     &=2 L_q^* E_q b_x+\mu_{\mathfrak m}(U v_x)+O(s^{-1}).           \tag{8}
 \end{split}
$$
For the second line $H$ fixes $q$ and $U$ pointwise on their values, while the inner products on $T_q$ are real and its infinitesimal $H$ action is skew. For the third use the normal derivative of the moment. The estimate on $V_0\Phi_0$ now gives $\dot q=O(s^{-1})$ and (6) gives $\omega=O(s^{-1})$, using the odd division in Small mass section 5 once in each broken gluino direction. In $s_{\rm BV}v_x$ differentiate $v_x=U^\dagger(\Phi_x-\Phi_0)$. The derivative of the frame has size $O(s^{-1})$ and the terms $\omega_x s q,\omega_0 s q$ are killed by $U^\dagger$. The terms from $c_H$ project to zero by invariance of the normal. This gives the first two lines of (2), up to $O(s^{-1})$. For $p$ the chiral projections of the scalar derivatives in the $Q$ shift kill $L_q X$ on the positive side and its conjugate on the negative side. The spinor central derivative restricts to the free one since $H$ acts trivially on $F$. The variation of the spinor frame and the action of $\omega$ cost $O(s^{-1})$. Thus the last line of (2) holds with the same error. No color contraction in this calculation has replaced a projected principal field by the sum of two fields.

The unbroken gauge terms reduce to the pure table by (8), smooth subgroup projection on links, the restricted clover and restriction of the adjoint spinors. The extra term of (7) is $O(s^{-2})$. These comparisons hold before discarding any heavy spinor insertion. In particular all coefficients of the projected source converge with the claimed rate to $e^{S_*}$, a function of the **retained** fields. Terms in the physical $V_0\phi$ and $V_0\psi$ have precisely the $b_\sigma,d_\sigma$ of [Matter (2)](matter_bv.md). The data in (2) are in the same light coordinates as the Gaussian of (1), rather than in a coordinate system which diagonalizes that Gaussian.

For domination one can work inside small fixed relative tubes. Before estimating the bond retain also $i(hE_q b_y-E_q b_x)/s$ in its expansion. The three leading terms are real orthogonal. The error is bounded by $C |X|(|X|/s+|v_y|/s+|b_y|/s^2)$, which can be made an arbitrarily small fixed multiple of $|X|$. Since $v_0=0$, the kinetic energy controls $\sum |X|^2+\sum|v|^2$ up to constants. By shrinking the tube, quadratic remainders involving $b$ in the moment can be bounded by a small multiple of $|b|$. Thus
$$
                  |b_x|\le C(|\mu(\Phi_x)|+|v_x|^2).
$$
Together these bounds give integrable tails $C\exp[-c(\sum |X|^2+\sum |v|^2+\sum |b|)]$ for the comparison. In the limit the same bound follows from (8). For the link coefficients use the weighted smooth extension on the gauge support. For the modified vertex, in the inner region $|X|,|v|,|b|\le s^\delta$ with sufficiently small fixed $\delta>0$, the selected matrices (3) of [Principal filter](principal_filter.md) are the exact cluster projections. Normalized polynomial columns and the separated contour give $O(s^{-1})$ errors with fixed polynomial losses for every fixed derivative. This holds also for $b_s=o(s)$ in that definition. Outside the inner region the derivatives of the spectral functions, the Jacobians, the velocities and all fixed exterior coefficients cost at most polynomial factors in $s$ and the variables, absorbed by the tails. In the inner region use (8), the smooth relative chart maps and the divided odd coordinates to bound differences of integrands by $O(s^{-1})$ times polynomials and the integrable tails. For the bosonic exponent use the sum of the two Gaussians times the exponent difference, also when first estimating its derivatives. These estimates justify the rate in the first line of (3) with the stated derivative property.

For clarity the numerical factors in this comparison can be obtained directly in the site coordinates. Write $d_q=|\det L_q|$ and $c_G=\operatorname{vol}G/\operatorname{vol}H$. Using probability frames, the leading site factors other than $\pi^{-n}$ are
$$
 \begin{array}{c|c}
  \text{root}& s^{2m}d_q c_G\,d{\rm vol}_{\mathcal M_*}\,db_0\\
  \text{other sites}&d_q c_G\,d^{2m}v_x\,db_x .
 \end{array}
$$
The root uses the coarea identity of Principal orbits and the $k$ normal displacements $b_0/s$. At the other sites the $s^k$ orbit factor cancels their $s^{-k}$ normal factor. The dependence of other sites on the root modulus gives only a triangular block in the Jacobian. Each link contributes $s^{-k}c_G^{-1}dX\,dh$. Dividing the broken summed gluino by $s$ supplies $s^{4kV}$. The odd saturation gives $[|y_+|^{4k}d_q^4]^V$ and the remaining odd law of [Two spinors](principal_spinors.md), the unbroken pure block and $A(h)$. The $b$ integral per site gives $(\sqrt{2\pi}/(2g))^k/d_q$ regardless of the shift in (8). Each $X$ gives $\pi^{k/2}/d_q$. All powers of $d_q$ cancel. The remaining $s^{2m}$ cancels $t^m$, yielding (1). Differentiation with the residual density differential using the proved derivative bounds gives the last line of (3).

## 5. Chart dependence and contacts

The assignment of $q$ is intrinsic to the scaled root modulo the gauge group. On a chart overlap one may change the section by the normalizer of $H$ and rotate the normal frame by a unitary matrix, both smoothly depending on the modulus. Their derivatives in the source field are multiplied by $\dot q=O(s^{-1})$. In the limit the transformations act fiberwise, with the corresponding cotangent lift on sources. The bare kinetic and saturation laws, the Gram matrix (1) of Two spinors and the restricted gauge measure transform accordingly. A section derivative in the vertical directions does not appear in the limit of (2). With modulus antifields one uses the full cotangent transformation, including the modulus covector change for a base-dependent frame. The limiting source is independent of those antifields, hence no $\partial_q$ term enters its divergence. Tests that retain modulus antifields are compared in their specified charts.

The theorem is local in the modulus for derivative estimates. With bounded spinor rows, gauge-invariant link tests and powers of transported scalar differences, one can exhaust the principal charts in the order of [Principal filter section 3](principal_filter.md#3-which-fields-the-result-describes). In particular the normalized physical laws need no exclusion of a positive-mass singular stratum. We make no uniform claim for a singular choice of coordinates, a derivative of a discontinuous choice of frame, or arbitrary insertions blowing up at a stratum. A root change for ordinary scalar differences is the linear subtraction of the new reference value, with the corresponding change of (2).

This calculation keeps the weight, the common local variation and the contact terms in a single density identity. The split projected matter spinors truly have (2) of Two spinors even though (2) above has the free transformation table. Thus the effective weighted Ward equation in (3) must use the displayed law, including its extra split-spinor terms. A replacement by two independent unrotated Gaussian columns would in general change the physical source contacts. See [the finite check](check_principal_bv.py).
