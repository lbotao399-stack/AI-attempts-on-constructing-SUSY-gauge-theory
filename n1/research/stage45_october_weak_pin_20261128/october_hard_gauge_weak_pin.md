# The October gauge coefficient at weak Majorana pinning

Fix the actual October history at depth \(k\ge2\), with \(L=3^k\) and identity terminal gauge links. Keep the bare Wilson coefficient \(4/g^2\). Use the normalized October noise kernels with a common positive stiffness multiplier \(\rho\) and the normalized W5 Majorana penalties \(a_j>0\). Denote by
\[
 a=\left(\sum_{j=0}^{k-1}a_j^{-1}\right)^{-1}
\]
the effective Majorana pin. Write \(\alpha_k(\rho,a)\) for the positive order-\(g^2\) shift in [PR 194][mass] and set \(\alpha_{k,\infty}(a)=\lim_{\rho\to\infty}\alpha_k(\rho,a)\). These are limits of the coefficient of the actual fixed-depth compact conditional law, with each \(\rho,a\) held fixed in that coefficient theorem.

Let \(\alpha_*\) be the [pinned transverse Wilson comparison coefficient][transverse], with the certified bound \(\alpha_*<0.665\). For every fixed depth and **every** fixed positive gauge stiffness, including \(\rho=1\) with the original gauge noise parameters, there is a strict gap \(\Delta_{k,\rho}>0\) such that
\[
 \alpha_k(\rho,a)=\alpha_*-\Delta_{k,\rho}+O_{k,\rho}(a)
 \qquad (a\downarrow0).
 \tag{1}
\]
There is an exact formula for \(\Delta_{k,\rho}\) in terms of the finite Bloch matrices of the actual October gauge predictor. The gap increases with \(\rho\) to the hard-gauge deficit, with bounds
\[
 \frac{3}{16L^4}
 \le \Delta_{k,\infty}
 \le \frac{3\pi^2}{8L^2}.
 \tag{1a}
\]
At fixed depth the finite-stiffness deficit is of order \(\rho\log(1/\rho)\) as \(\rho\downarrow0\). The endpoint at \(a=0\) is a limit of coefficients from positive Majorana pins. For every fixed \(\rho\) one can choose strictly positive W5 penalties for which the actual compact conditional coefficient is below \(\alpha_*\), hence below \(0.665\). Together with the [stiffness range theorem][stiffness] this also gives a unique finite positive stiffness matching the numerical coefficient \(\alpha_*\) for every sufficiently small fixed effective pin. Matching the coefficient of the physical thermal Ward trajectory requires a separate calculation of that trajectory.

## Exact pin composition and the stiff Gaussian

Use the nested gauge forests built from the paths of the literal W5 averages. Every W5 path on these forests is identity in its own gauge coordinates. For the periodic spin reference the exact maps \(Q_j\) are then fixed real coisometries. Their product \(Q=Q_{k-1}\cdots Q_0\) has coefficient \(L^{-2}\) on each fine site of a cell, and \(P_{\rm cell}=Q^\dagger Q\) projects onto piecewise constant fields on terminal cells. More generally, before forest fixing the same coisometry property holds because the row paths are orthogonal transports with disjoint cells. In the joint Gaussian penalty use \(\zeta_j=\psi_{j+1}-Q_j\psi_j\). The normalized errors have covariances \(a_j^{-1} C^{-1}\). Under the exact composition,
\[
 \chi=Q\psi_0+\sum_j Q_{k-1}\cdots Q_{j+1}\zeta_j.
\]
The noises are independent in these coordinates and the maps commute with the spin charge form. The terminal noise covariance is therefore \(a^{-1}C^{-1}\). Coefficientwise Gaussian integration gives the effective normalized pin of strength \(a\), also with the original fermion source kept. No inverse on compact rough histories is needed for this composition.

At identity and bare mass zero the fine matrix for the conditional Schur calculation is \(D_0+aP_{\rm cell}\), where \(D_0=D_W(I,0)\). Expanding \(D_W(\exp(g u_0),0)=D_0+gD_1(u_0)+g^2D_2(u_0)+O(g^3)\) in Pauli angles, the quadratic coefficient on a constant terminal spin-color field \(q\) is
\[
 L^{-4}\operatorname{Re}\langle {\bf q},
   [D_2(u_0)-D_1(u_0)G_aD_1(u_0)]{\bf q}\rangle,\qquad
 G_a=(D_0+aP_{\rm cell})^{-1}.
 \tag{2}
\]
Here \({\bf q}\) is \(q\) at every fine site, and angles exponentiate as \(\exp(igu_0\cdot\sigma/2)\). Indeed the flat solution \(aG_aQ^\dagger\chi\) is \(L^{-2}{\bf q}\) and the identical left solution follows from \(D_0^\dagger{\bf q}=0\). Summing this expression over an orthonormal spin-color basis and dividing by \(12V_k\) gives the fine normalization \(1/(12V_0)\) in (2) after removing \(L^{-4}\). It is the same Hessian contraction as in [PR 194][mass], whose body Taylor terms cancel from this leading coefficient.

Let \(A_j\) be the derivative of the actual smooth October gauge prediction at identity, acting on the full level-\(j\) arrays before forest fixing. Write \(T=A_{k-1}\cdots A_0\) and use the fixed-depth gauge Hessian of the [stiffness calculation][stiffness],
\[
 H_\rho=d_0^\dagger d_0+\rho D^\dagger D,\qquad
 (Du)_j=w_j(u_{j+1}-A_ju_j),\qquad u_k=0 .
\]
Here \(d_j\) is the directed plaquette curl and \(w_j>0\) are the noise square-root Hessian coefficients. For the positive stiffness coefficient the gauge covariance is \(H_\rho^{-1}\). All these operators, and the quadratic form in (2), commute with terminal translations. Their thermodynamic trace per cell is the average over terminal Bloch momenta \(\xi\in[-\pi,\pi)^4\), normalized by \((2\pi)^4\). At fixed \(a>0\) the integrand is bounded because the flat pin has a positive gap and \(H_\rho^{-1}\preceq H_1^{-1}\) for \(\rho\ge1\). In each fiber, the stiff limit is the inverse of \(d_0^\dagger d_0\) restricted as a quadratic form to \(\ker D\), extended by zero. This follows by decomposing the fiber into \(\ker D\) and its orthogonal complement and taking the block inverse. Bounded convergence justifies the stiffness limit of the trace.

## Transverse description at nonzero Bloch momentum

For \(\xi\ne0\), write the fine angle array as \(u_0=A+\nabla_0\theta\) by the ordinary linear lattice Hodge decomposition. Here \(A\) is transverse and \(\nabla_0\) is the fine site-to-link gradient. In such a fiber no fine Fourier alias has zero momentum. Let \(f=Du\) and define
\[
 Sf=\sum_{j=0}^{k-1} A_{k-1}\cdots A_{j+1}w_j^{-1}f_j .
\]
The empty product is the terminal identity. Unrolling the residual equations gives \(Tu_0+Sf=u_k=0\). Prediction covariance maps gradients to the coarse gradients of the site fields restricted to roots. If \(P_{{\rm t},\xi}\) is the transverse projection on the terminal cochains in this fiber, the angle history therefore satisfies
\[
 F_\xi A+P_{{\rm t},\xi} S f=0,\qquad F_\xi=P_{{\rm t},\xi}T .
 \tag{3}
\]

Conversely, given a transverse \(A\) and a residual array \(f\) satisfying (3), \(TA+Sf\) is a terminal gradient. Choose \(\theta_k\) with \(\nabla_k\theta_k=-TA-Sf\). Extend it to the fine lattice as a constant value on each terminal cell and set \(u_0=A+\nabla_0\theta\) with this extension. The fine extension of the gradient vanishes inside terminal cells and repeats the known terminal gradient components across their boundaries. Define intermediate links by \(u_{j+1}=A_j u_j+w_j^{-1}f_j\). The resulting terminal field is zero. Apply the compatible infinitesimal forest gauges from the coarsest integrated level down. At each level the angle correction vanishes at the next roots and extends to finer levels compatibly. The two terms of each residual shift by the same gradient, so every \(f_j\) is preserved. The fine transverse projection is also preserved. This gives a forest-fixed history with the given \(A,f\). It is unique because any difference has \(d_0u_0=Du=0\) and \(H_1\) is positive. This finite-dimensional map is linear in each nonzero fiber.

The conditional angle Gaussian is therefore the product Gaussian of the bare transverse \(A\) and independent residuals with covariance \(\rho^{-1}I\), restricted to (3). In fact the linear change of variables contributes a constant Jacobian in each fiber, and the gauge quadratic becomes \(\|d_0A\|^2+\rho\|f\|^2\). Its fine transverse covariance is
\[
 \begin{split}
 N_\xi&=P_{{\rm t},\xi} SS^\dagger P_{{\rm t},\xi}
               \quad\hbox{on terminal transverse cochains},\\
 C_{\xi,\rho}
   &=C_\xi-C_\xi F_\xi^\dagger
       (F_\xi C_\xi F_\xi^\dagger+\rho^{-1}N_\xi)^{-1}F_\xi C_\xi ,
 \end{split}
 \tag{4}
\]
where \(C_\xi\) is the bare transverse covariance. Indeed the last summand of \(Sf\) is \(w_{k-1}^{-1}f_{k-1}\), so \(N_\xi\succeq w_{k-1}^{-2}I\) on the terminal transverse space. Integrating the residual Gaussian fixes its terminal transverse output at \(-F_\xi A\) with covariance \(\rho^{-1}N_\xi\). Equivalently \(C_{\xi,\rho}^{-1}=C_\xi^{-1}+\rho F_\xi^\dagger N_\xi^{-1}F_\xi\).

At infinite stiffness, (4) becomes the conditioned covariance on \(\ker F_\xi\),
\[
 C_{\xi,\infty}=C_\xi^{1/2}(I-\Pi_\xi)C_\xi^{1/2},
 \qquad
 \Pi_\xi=P_{\operatorname{ran}(C_\xi^{1/2}F_\xi^\dagger)} .
 \tag{4a}
\]
On fine midpoint Fourier aliases \(p=(\xi+2\pi n)/L\), \(C_\xi\) is diagonal on transverse polarizations with eigenvalues \(\widehat p^{-2}\). The actual covariance of the forest-fixed fine angles has a uniform bound for each \(\rho>0\) because \(H_{\rho,\xi}\succeq\min(1,\rho)H_{1,\xi}\), with a uniform lower spectral bound on \(H_{1,\xi}\) from fixed-depth gauge stability. The same bound with \(\rho=1\) holds in the hard limit. This bound is for the actual conditional angle covariance. The unconstrained transverse covariance has the usual \(|\xi|^{-2}\) singularity.

## A uniform integrable pin removal

For a nonzero terminal fiber, the inverse of free \(D_0\) exists. On its low free alias \(p=\xi/L\), it is proportional in norm to \(1/|\xi|\) near zero. Every other alias has Wilson scalar part uniformly positive at fixed \(L\) near \(\xi=0\). In the alias basis, \(P_{\rm cell}\) is the rank-one spatial projection onto the cell average tensor the spin-color identity. Its unit spatial vector has low alias of modulus \(1+O_k(|\xi|)\), and all its other coordinates are \(O_k(|\xi|)\) because they vanish at zero. This follows directly by Fourier transformation of the uniform \(L^4\)-site cell vector.

The high alias block of \(D_0+aP_{\rm cell}\) therefore has uniformly positive Hermitian part near \(\xi=0\). Eliminating it leaves the low matrix \(D_0(\xi/L)+a|v_0(\xi)|^2I\) plus an operator of norm at most \(C_k a^2|\xi|^2\). The low matrix before that correction is normal with least singular value at least \(c_k(|\xi|+a)\), by the free Wilson scalar and Clifford terms. Taking \(a\) and the fixed neighborhood sufficiently small absorbs the correction. The block inverse gives \(\|G_a\|\le C_k/(|\xi|+a)\) there. Outside the neighborhood all free Wilson scalar modes have a fixed positive lower bound, so the same inequality holds with enlarged \(C_k\). The inverse identity then gives
\[
 \|G_a-D_0^{-1}\|\le
 \frac{C_k a}{|\xi|(|\xi|+a)}\qquad(\xi\ne0).
 \tag{5}
\]
The constant-field vertices in (2) have bounded operator norms from fine angles to fine fields in each fiber. Combining (5) with the uniform conditional covariance bound gives a difference at most \(C_{k,\rho}a\) by radial integration in four dimensions. The same estimate gives the first derivative at \(a=0\). With \(G_0=D_0^{-1}\) in the nonzero fibers,
\[
 G_a=G_0-aG_0P_{\rm cell}G_0+O_k\bigl(a^2|\xi|^{-3}\bigr)
\]
by a second use of the inverse identity. The error is integrable against the uniformly bounded conditional covariance, so the conditional coefficient at each fixed stiffness, including its hard limit, admits an expansion to first order in \(a\) with \(O_{k,\rho}(a^2)\) remainder. Its first derivative is the corresponding conditional Gaussian pairing of the scalar quadratic term in (2) with \(D_1G_0P_{\rm cell}G_0D_1\) in place of the bracket. The finite-dimensional trace factors in a terminal fiber depend on \(k\) only. The zero Bloch fiber has zero weight in the infinite-volume coefficient.

For an explicit continuity constant in (1), let \(h_k>0\) be a uniform lower spectral bound for \(H_{1,\xi}\). Put \(r=|\xi|\). Every fine alias has \(\widehat p^2\ge4r^2/(\pi^2 L^2)\). Since the scalar part of \(D_0(p)\) is \(\widehat p^2/2\) and its squared singular values are at least \(\widehat p^2\), accretivity and the inverse identity give the simpler bound \(\|G_a-G_0\|\le a\pi^3L^3/(4r^3)\). Each of \(D_1(u_0){\bf q}\) and \(D_1(u_0)^\dagger{\bf q}\) has squared norm at most \(16\|q\|^2\|u_0\|^2\), by the eight site hops and the two endpoints of every link. In the hard limit the fine angle covariance trace per terminal fiber is at most \(12L^4/h_k\). Finally \(\int_{[-\pi,\pi)^4}|\xi|^{-3}d^4\xi/(2\pi)^4\le1/(4\pi)\), using the four-ball of radius \(2\pi\). With the normalization in (2) these give
\[
 |\alpha_k(\rho,a)-\alpha_k(\rho,0)|
   \le \frac{12\pi^2 L^3}{\min(1,\rho)h_k}\,a .
 \tag{6}
\]
This explicit bound does not require the low alias estimate used to obtain the derivative.

## Strict comparison with the bare transverse coefficient

The unpinned scalar in (2) is invariant under \(u_0\mapsto u_0+\nabla_0\theta\). To see this on a periodic torus, let \(P_c\) project onto the globally constant fine spinors and let \(R=D_0^{-1}\) on their complement and zero on \(P_c\). A first-order gauge shift changes \(D_1\) to \(D_1+[X,D_0]\) and \(D_2\) to \(D_2+[X,D_1]+\tfrac12[X,[X,D_0]]+D_1(\omega)\) for an on-site infinitesimal adjoint gauge rotation \(X\). The last term accounts for the second-order difference between the gauge-transformed path and the exponential of the shifted linear angles. Using \(D_0R=RD_0=I-P_c\) shows that the change of the constant compression of \(D_2-D_1RD_1\) is
\[
 [P_cXP_c,P_cD_1P_c]+P_cD_1(\omega)P_c.
\]
Its real spin-color trace is zero. The commutator has trace zero, and the Hermitian Wilson first variation between constant fields is zero by its bond-square form. This identity can be applied to real pairs of nonzero Bloch fibers and then to their scalar quadratic symbols. It therefore removes the forest gradient from the unpinned fiber coefficient.

For transverse \(A\), the Wilson Hermitian first-order vertex annihilates the incoming constant spinor since its Fourier multiplier is proportional to \(\sum_\mu\widehat p_\mu A_\mu(p)=0\). The skew first-order vertex gives a nonnegative quadratic contribution through \(\operatorname{Re}D_0^{-1}\succeq0\). The full quadratic multiplier on each transverse fine Fourier alias, in the fine volume normalization, is the compression of the diagonal link multiplier
\[
 K_{\mu\mu}(p)=\frac13+
      \frac23\,\frac{W(p)}{W(p)^2+\sum_\nu\sin^2 p_\nu}
           \cos^2(p_\mu/2).
 \tag{7}
\]
The first part is the tadpole. The identity \(\sum_q\|J(b)q\|^2=8|b|^2\) and the factor \(1/2\) from the Wilson bond square give \(1/3\) after dividing by twelve. The skew vertex is \(J(A_\mu(p))\gamma_\mu\cos(p_\mu/2)\) summed over \(\mu\). Since the Hermitian part of the free inverse is scalar on spin, the Clifford and adjoint color trace identities give a factor eight for each matching pair of link and color indices and zero for the others. This gives the second term in (7). Because \(0\le W/(W^2+\sum_\nu\sin^2p_\nu)\le1/2\), the transverse compression satisfies \(I/3\preceq K\preceq2I/3\).

Write \(K_\xi\) for the collection of these compressed multipliers over all fine aliases. The exact missing transverse contribution is
\[
 \Delta_{k,\rho}=\alpha_*-\alpha_k(\rho,0)
 = \frac1{L^4}\int
    \operatorname{Tr}\bigl[K_\xi(C_\xi-C_{\xi,\rho})\bigr]\,
    \frac{d^4\xi}{(2\pi)^4}.
 \tag{8}
\]
The unconditional Gaussian contraction of (7) is the zero incoming momentum integral in [PR 183][transverse]. Formula (8) uses \(V_0=L^4 V_k\) and applies even though the conditional covariance couples different aliases.

The operator \(d_kT\) has rank nine on its transverse domain for almost every terminal \(\xi\). To check the rank, first allow every fine direction. On the low alias near zero the map \(T\) to terminal links is invertible across the four link directions and three colors. At zero it takes a constant angle to \(L\) times that angle by local affine gauge covariance. The low alias normalizations give an irrelevant nonzero common scalar. At nearby nonzero \(\xi\) the terminal curl has rank three per color, giving rank nine for \(d_kT\). This matrix in cell coordinates is a finite trigonometric polynomial. One of its rank-nine minors is nonzero at some \(\xi\), so its vanishing set has measure zero. Finally \(d_kT\) kills fine gradients by prediction covariance, so restriction to the transverse space preserves rank. The terminal transverse projection has the same rank on \(T A\) as the terminal curl, since both have terminal gradients as kernel. Thus \(F_\xi\) has rank nine almost everywhere. By (4) the covariance removal is nonzero and positive semidefinite almost everywhere for every \(\rho>0\), giving \(\Delta_{k,\rho}>0\). The inverse expression in (4) shows that the removal grows with \(\rho\) and tends to (4a). The integrable upper bound \(C_\xi\preceq C_k|\xi|^{-2}I\) gives convergence of (8). At the endpoint, \(C_\xi\succeq I/16\) on the transverse space, so
\[
 \operatorname{Tr}(C_\xi-C_{\xi,\infty})
    =\operatorname{Tr}(\Pi_\xi C_\xi)\ge 9/16
\]
for almost every \(\xi\). The opposite bound is \(\operatorname{Tr}(\Pi_\xi C_\xi)\le9\pi^2L^2/(4|\xi|^2)\) by the same alias lower bound used above. On the terminal momentum cube, \(\int|\xi|^{-2}d^4\xi/(2\pi)^4\le1/4\) by the ball of radius \(2\pi\). Inserting the lower and upper multipliers \(1/3\) and \(2/3\) from (7) in (8) proves (1a), including the stated uniform dependence on \(L\). Equation (6) restores the pin error and proves (1).

The same covariance formula determines the small-stiffness order. For small \(r=|\xi|>0\), the fine low-alias and terminal transverse projections in midpoint coordinates differ by \(O_k(r)\). Their normalized lattice momentum directions both approach \(\xi/r\) uniformly as \(r\to0\). On that low alias, \(T\) is a nonzero scalar identity plus \(O_k(r)\). Consequently \(F_\xi\) maps the low-alias transverse space onto the terminal transverse space with its least singular value bounded below at fixed \(k\). The fine low-alias covariance eigenvalues have order \(r^{-2}\), and the other aliases are bounded at fixed depth. The terminal matrices \(F_\xi C_\xi F_\xi^\dagger\) and \(F_\xi C_\xi^2 F_\xi^\dagger\) are thus bounded above and below by fixed multiples of \(r^{-2}I\) and \(r^{-4}I\), respectively. Since \(N_\xi\) has two-sided uniform bounds, taking the cyclic trace in (4) gives, throughout a sufficiently small fixed ball,
\[
 \operatorname{Tr}(C_\xi-C_{\xi,\rho})
 \asymp_k \frac{\rho}{r^2(r^2+\rho)} .
 \tag{9}
\]
Outside the ball the trace is \(O_k(\rho)\) as \(\rho\downarrow0\). The multiplier \(K_\xi\) is uniformly bounded above and below. Integrating (9) radially in four dimensions proves \(\Delta_{k,\rho}\asymp_k\rho\log(1/\rho)\) for small \(\rho\).

For example, fix \(\rho>0\) and choose \(0<a<\Delta_{k,\rho}\min(1,\rho)h_k/(24\pi^2L^3)\). The positive W5 choices \(a_j=ka\) give that effective pin, and (6) makes the actual coefficient at this very stiffness strictly below \(\alpha_*\). A choice \(0<a<h_k/(128\pi^2L^7)\) also gives a strict deficit at the hard endpoint using (1a). The [stiffness range theorem][stiffness] gives the unique crossing of \(\alpha_*\) as \(\rho\) varies at those penalties. These comparisons use the free transverse comparison number. The prescribed physical Ward coefficient remains a separate estimate.

[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/194
[transverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/thermal_schur_mass.md
[stiffness]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8d3cc3a5a3ccfc0dea1b98b31a41799d6d33582/n1/research/stage45_october_stiffness_response_20261128/october_stiffness_and_ward.md
