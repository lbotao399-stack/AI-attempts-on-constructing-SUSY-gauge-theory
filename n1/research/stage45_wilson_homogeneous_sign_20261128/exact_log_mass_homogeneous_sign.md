# Negative Pfaffian at the exact logarithmic mass

Fix \(\alpha,K>0\) and set \(g_N^2=K/\log N\). At every sufficiently large even \(N\) for which \(t_N=\alpha g_N^2\) is transcendental, there are periodic homogeneous fundamental \(SU(2)\) links on the antiperiodic thermal lattice with negative oriented adjoint Wilson–Majorana Pfaffian at precisely the bare mass \(-t_N\). Their fundamental plaquette curvature is \(O(g_N^2)\). The result holds for all sufficiently large even \(N\) if \(\alpha K\) is algebraic. For arbitrary \(\alpha,K>0\) it holds at least on all sufficiently large members of \(N=2p\), with \(p\) an odd prime. More generally the possible excluded even sizes lie among the powers of one integer.

## Moving the target crossing by changing the links

Use the [fixed-harmonic construction](asymptotic_homogeneous_sign.md) and the [odd-harmonic scaling](log_scale_homogeneous_sign.md), with small parameter \(s\) and physical target momentum \(p=s p_0\). Add a real parameter \(d\) by replacing every analytic link amplitude by \((1+d)a_\mu(f,c)\). The three retuning equations from the fixed-harmonic proof have the same invertible Jacobian in \((f,c,\tau)\) at \(s=d=0\). They define an analytic family \((f(s,d),c(s,d),\tau(s,d))\) that is even in \(s\).

For \(s=0\), the leading kernel along this family is described directly in the rotated continuum frame. Set \(c=0\) and adjust \(f\) to keep the simple rank-five Weyl kernel by the one-variable implicit function theorem. The Weyl determinant is real on this slice, since conjugation by \(\sigma_3\otimes I\) maps the Weyl block to its adjoint. Its derivative in \(f\) at \(d=0\) is nonzero by the quartic certificate. The left and right Wilson expectations remain equal on this slice. Their common value \(\tau(0,d)\) solves the remaining retuning equation. In fact, if \(P\) is the fixed null projector at \(d=0\) and \(Q=I-P\), the null space at \(d\) is the graph on \(P\) of \(-[Q\mathcal L_0(d)Q]^{-1}Q\mathcal L_0(d)P\). This graph map preserves chirality. The first \(s\) derivative of the Schur complement is the pullback of \(\mathcal L_1\) to the graph, so both its diagonal matrix elements vanish when the Wilson mass equals the common expectation. Uniqueness of the three-variable retuning then identifies the described slice with its \(s=0\) values.

Let \(P(d)\) denote the moving orthogonal projector onto the leading two-dimensional chiral kernel. Then
\[
 \tau(0,d)=\tfrac12\operatorname{Tr}(P(d)W_{2,\mathrm{full}}(d)),\qquad
 W_{2,\mathrm{full}}=I_4\otimes\tfrac12\sum_\mu H_\mu^2.
\]
At \(d=0\), the reduced inverse \(R=(\mathcal L_0+P)^{-1}-P\) gives
\[
 P'(0)=-P\mathcal L_0' R-R\mathcal L_0' P.
\]
The [exact derivative certificate](certify_exact_log_mass.py) differentiates the leading kernel equation, solves for \(f',c'\) with the same off-diagonal Jacobian, forms \(P'\) and \(W_{2,\mathrm{full}}'\), and obtains \(\partial_d\tau(0,0)=88\bmod109\). This witnesses a nonzero exact algebraic derivative by the same minimal-polynomial and denominator argument as in the fixed-harmonic certificate. Run `python3 -B certify_exact_log_mass.py` in the same directory as the two original certificate files.

At each small \(d\), the retuned Schur complement at mass \(-s^2\tau(s,d)\) is a scalar with leading power \(s^4\) in the unscaled \(\Gamma D\). Its coefficient is nonzero near \(d=0\) by continuity from \(d_3/2\). The two simple real target mass roots from the odd-harmonic proof therefore extend analytically as
\[
 T_\pm(s,d)=s^2\tau(s,d)+s^4 z_\pm(s,d).
\]
Indeed, the centered Schur determinant after dividing the low matrix by \(s^4\) is analytic in \(s,d,z\), and at \((s,d)=(0,0)\) its two \(z\) zeros are simple. The divided Schur matrix is analytic even though the unscaled high inverse is of order \(s^{-1}\), since the high block of \(\mathcal L=\Gamma D/s\) has an analytic inverse. In particular, \(\partial_d T_\pm(s,0)/s^2\to\partial_d\tau(0,0)\ne0\), and this derivative stays bounded away from zero after dividing by \(s^2\) throughout a fixed sufficiently small \(d\) interval.

Choose \(s=s_N\) by the nearest odd harmonic from the odd-harmonic proof. The prescribed \(t_N\) differs from \(T_+(s_N,0)\) by \(O(s_N^4)\). Varying \(d\) by \(O(s_N^2)\) therefore makes the simple root \(T_+(s_N,d)\) equal exactly to \(t_N\). The target mass determinant has nonzero derivative with respect to this link variation at the root, by differentiating its root equation and using both \(\partial_t\det D\ne0\) and \(\partial_d T_+\ne0\). Thus the target zero set at the fixed mass is a smooth real hypersurface near these links.

## Separation on a fixed mass slice

For a fixed lattice take the rational stereographic quaternion chart on each fundamental link, with real coordinates \(x\in\mathbb R^{12}\). The chart contains the small-link configuration and is dense in \(SU(2)^4\). All coefficients of the homogeneous mass polynomials
\[
 P_k(t,x)=\det(D_k(0,x)-t I)
\]
are rational functions of \(x\) over \(\overline{\mathbb Q}\). This is because the adjoint rotations are rational in the chart coordinates and the Fourier phases are roots of unity. Put \(B(x)=\prod_{\mu}(1+|x_\mu|^2)\), where the polynomial sum of squares is used, so every denominator divides a power of \(B\). Each \(P_k\) is monic in \(t\).

For \(q\ne\pm p\), the mass resultant of \(P_p,P_q\) is nonzero by the separation lemma in the odd-harmonic proof. It is nonzero in the rational chart as well, since that chart is dense. Thus these polynomials share no factor of positive \(t\) degree over \(\overline{\mathbb Q}(x)\). Clearing denominators and removing the factors dividing \(B\) gives two polynomials coprime in \(\overline{\mathbb Q}[t,x]\). A remaining common factor independent of \(t\) would divide each leading coefficient, which before removal is a product of factors of \(B\). The resulting polynomials are also coprime over \(\overline{\mathbb Q}(t)[x]\) by localization.

For a transcendental value \(t_N\), the evaluation \(t\mapsto t_N\) identifies \(\overline{\mathbb Q}(t)\) with \(\overline{\mathbb Q}(t_N)\). The two specialized numerators stay coprime after extending this coefficient field to \(\mathbb C\). One way to see this is to choose any variable in which a putative common factor has positive degree. The univariate resultant in that variable over the fraction field of the other variables would be zero over \(\mathbb C\) and hence over the smaller field, contradicting coprimeness there. A real zero of the original mass polynomial is a zero of its numerator with the same local order, since \(B(x)>0\) in the real chart.

On a sufficiently small neighborhood of the smooth target zero hypersurface at \(t_N\), each other zero set therefore has empty relative interior. Indeed, take a coordinate whose partial derivative of the target numerator is nonzero and represent its local zero set as a graph over the other coordinates. If another numerator vanished on a relatively open subset of that graph, the resultant in the graph coordinate would vanish on a real open set of the remaining coordinates. It would vanish identically, contrary to coprimeness. By applying the finite collection of these open dense conditions within the target hypersurface, perturb the links arbitrarily little at the fixed mass until exactly the target pair has zero determinant. The target has nonzero transverse link derivative there. Perturb the links across it, still holding the mass fixed. Its single pair determinant changes sign, while all other pair determinants stay nonzero. One of the two sides has a negative oriented Pfaffian. The last perturbations may be arbitrarily small, in particular of link order \(s_N^4\), so the plaquette curvature estimate and the order \(N^4s_N^4\) unweighted action of the odd harmonic construction persist.

## Lattice sizes

Hermite–Lindemann gives transcendence of \(\log N\) for every integer \(N>1\), since its exponential is the nonzero algebraic number \(N\). Hence \(t_N\) is transcendental when \(\alpha K\) is nonzero algebraic. For general \(\alpha K>0\), if \(t_{N_1},t_{N_2}\) are both algebraic then \(\log N_2/\log N_1\) is algebraic. It must be rational, since otherwise Gelfond–Schneider would make \(N_1^{\log N_2/\log N_1}=N_2\) transcendental. Thus all integer sizes with algebraic \(t_N\), if any, are multiplicatively dependent and lie among the powers of a single primitive positive integer. Distinct sizes \(2p\) with \(p\) odd prime are multiplicatively independent, so at most one of them is excluded.

## A single-link transverse crossing

At the separated homogeneous configuration of zero Pfaffian, the full oriented Pfaffian has nonzero mass derivative, since precisely one momentum pair contributes a simple root. This defines a smooth local crossing mass as a function of all links, including nonhomogeneous ones. Along homogeneous links it is the target crossing mass, so its derivative in the common-scaling tangent direction has magnitude at least a positive constant times \(s_N^2\). In taking the separating perturbation above one can preserve this bound by making the perturbation arbitrarily small. Each of the four homogeneous link tangent vectors has norm of order at most \(s_N\).

The full Pfaffian is translation invariant. The thermal shift in time is a signed permutation on the sites, and tensoring with the spin and color multiplicity 12 makes the determinant of that change of basis positive. The crossing mass therefore has the same one-link derivative at each site for any given direction and tangent vector at the homogeneous configuration. The homogeneous derivative is the volume \(N^4\) times the sum of those four single-link derivatives. Thus some link has a unit tangent derivative of the crossing mass with magnitude at least a positive constant times \(s_N/N^4\). Since the mass derivative of the Pfaffian is nonzero, this is also a transverse sign crossing obtained by moving just that link at fixed mass.
