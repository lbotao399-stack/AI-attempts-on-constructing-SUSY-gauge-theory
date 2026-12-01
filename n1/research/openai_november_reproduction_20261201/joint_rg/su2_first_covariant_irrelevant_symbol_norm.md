# First generated endpoint: a covariant irrelevant-kernel decomposition

This is for the literal #157 first-shell Schur kernel at bare mass zero, before the gauge integral. It controls all flat fermion momenta and gives a curvature-priced error for nonflat fields. Constants depend on one fixed blocking factor \(L\); no analytic dependence of a later generated action is assumed.

Use the oriented lift and fix a particular shortest fine straight-coordinate path \(\pi_{xy}\) between the coarse roots \(x,y\) for each lifted endpoint displacement \(r=y-x\). Let \({\cal U}_{xy}\) be its adjoint transport; for a coarse nearest neighbor it is the actual straight coarse transport \(T_e(U)\). In this formula displacements are taken on the cover and an AP sign is attached when projecting a lifted term to the finite torus. Write \(k_L(r)=D'_L(1;0)(r)-D_W(1;0)(r)\) on the infinite cover. It is a spin matrix, scalar in color. Then
\[
 D'_L(U;0)=D_W(T(U);0)
          + \sum_{r} k_L(r)\,{\cal U}_{x,x+r}
          + {\cal R}_L(U).
\]
The middle expression uses the indicated operator kernel, not a trace over \(r\). There are \(\kappa_L,C_L>0\), independent of finite periods, with
\[
 \sum_{r}e^{\kappa_L |r|}\|k_L(r)\| \le C_L,\qquad
 \sup_x\sum_{y\ {\rm on\ lift}}
    e^{\kappa_L |y-x|}\|{\cal R}_L(U)_{xy}\|
       \le C_L\sup_p\|1-U_p\|.
\]
Here flat plaquettes imply \({\cal R}=0\) on the cover even at nontrivial toron; all holonomy is retained in \({\cal U}\) and thermal projection, not gauged away on the torus.

To prove this, use the exact \#157 tube and the grouped-power expansion for \(M^{-1}\) already used for the pressure/mass marks. Each group lies in a fixed box of bounded diameter and its entries have a strictly contracting absolute rooted row invoice. A product of \(b\) groups has connected lifted geometry of diameter \(O_L(b+1)\) and exponentially summable total actual coefficient/atom norm at flat or nonflat fields. Moreover an entry group is holomorphic in all its local link variables on the same compact tube, with each rooted first derivative bounded by the same fixed Cauchy radius and the reduced \(b\)-group invoice (a factor at most \(C_L(b+1)\)). For a fixed lifted atom support, choose a finite rooted coordinate tree in the full enclosing coordinate box, fixing the initial coarse root and the reference path to the terminal root. In tree gauge each local word from identity, including all arguments of all \(b\) groups, differs by at most \(C_L(b+1)^p \sup_p\|1-U_p\|\) for a fixed integer \(p\): express each tree loop as a product of conjugated elementary plaquettes with polynomial area in the box diameter. One can choose the reference coordinate path as part of the usual ordered coordinate tree rooted at the initial vertex. The link Lipschitz bound is global on the compact group: geodesic interpolation to identity has length bounded by a constant times \(\|1-U\|\), so a fixed complex branch joining far fields is not needed. Gauge covariance at the two endpoints then transports every flat atom by \({\cal U}_{xy}\). The polynomial is absorbed by decreasing the exponential support price. These comparisons hold for individual lifted atoms also when their projection wraps on a finite torus. This proves the bound for the exact Schur row, not a substituted Wilson inverse.

For the flat residual, exact \(D'_L(1;0)(q)\) matches \(D_W(q;0)\) to Taylor order two on the whole four-dimensional flat Brillouin zone near zero, by the audited mixed-direction calculation. The exponential kernel moments \(\sum_r r^\alpha k_L(r)=0\) hold for every multi-index \(|\alpha|\le2\); in particular the flat symbol satisfies a bound \(C_L(\sum_\mu4\sin^2(q_\mu/2))^{3/2}\) for all real \(q\), not only along coordinate axes. The known explicit cubic jet is nonzero. Curvature-priced operators, singly inserted into the Schur endpoint, may include Pauli-type terms and **are not** assigned the cubic flat weight. To use centered predictor or actual coarse output links instead of \(T_e\), one needs to retain the corresponding \(D_W(V)-D_W(T(U))\) mismatch; it is not part of this bound. This does not yet control gauge integration at nonflat coarse \(V\), or the X2b transverse endpoint Hessian/sign.
