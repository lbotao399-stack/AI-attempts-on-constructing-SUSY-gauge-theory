# Complete oriented heavy sea on the native adjacent two-link cap

Work on \(36^3\times N_t\), \(N_t=36,38\), at \(m=-1/2,\ \beta=4\log36\) with original AP time. The only active links are the same positive spatial bond from \(x\) to \(y=x+\widehat 1\), on two consecutive slices, with arbitrary \(u,v\in SU(2)\). All other links are trivial. Use a pair away from the seam (the AP translation signs permit arbitrary placement).

## Uniform invertibility on the full quaternion fiber

Write \(P=(1-\gamma_1)/2,\ Q=(1+\gamma_1)/2\). The defect \(V=D(u,v)-D_{\text{flat}}\) maps the two input subspaces \(xQ,yP\) on each active slice to \(xP,yQ\), with each directed change exactly an adjoint rotation minus identity times its fixed projector. The map between active subspaces has norm at most \(2\) (a direct sum of a single off-diagonal two-endpoint swap per slice), and rank at most \(24\). Let \(T\) be the compression of the free inverse from the output to the input. For temporal displacement \(h=0,1\) and neighboring spatial displacement the same-spin surviving scalar is
\[
 t_h=\frac1{36^3N_t}\sum_p \cos(hp_0)\,
 \frac{a_p\cos p_1-\sin^2p_1}{a_p^2+\sum_{\mu=0}^3\sin^2p_\mu},
 \qquad a_p=7/2-\sum_\mu \cos p_\mu.
\]
At the same spatial point only opposite-\(\gamma_1\) spin survives. It is zero on a common slice, and at adjacent slices it has magnitude
\[
 c=\frac1{36^3N_t}\sum_p\frac{\sin^2p_0}{a_p^2+\sum_\mu\sin^2p_\mu}.
\]
In these sums \(p_0\) uses AP frequencies, all spatial directions periodic. Indeed the free numerator is \(a_p-i\gamma_\mu\sin p_\mu\); reflections kill unused Clifford components, the \(\gamma_1\) term gives the displayed negative \(\sin^2p_1\) on the two matched orientations, and \(\gamma_0\) is an isometry between complementary spin spaces. On two times the decomposed compression is a sum of an endpoint-swap block with coefficient \(t_0\), its time-swap counterpart with coefficient \(t_1\), and a same-endpoint time-antisymmetric block with coefficient \(c\); each block factor has norm one. Thus \(\|T\|\le |t_0|+|t_1|+|c|\). The 48-digit outward replay gives \(t_0\approx -.03168690559,\ t_1\approx-.01839128494,\ c\approx .04992637752\), with \(\|T\|<.101\) at both rectangles.

The selected determinant has the form \(\det(I+T V_{\rm active})\) on at most \(24\) dimensions. No eigenvalue of the update exceeds \(.202\) in modulus; no zero occurs for any pair \(u,v\). The connected \(SU(2)^2\) fiber consequently has the same Pfaffian orientation as the flat reference everywhere. Moreover
\[
 .06<(.798)^{12}\le p(u,v)/p_{\rm flat}\le(1.202)^{12}<10.
\]
This lower bound uses the actual full AP sea, not a spectator-color determinant or an assumed absolute Pfaffian.

## Sign of the true paired magnetic leaf contraction

At \(A=5\beta\), the two exterior spatial-link staple factors give \(e^{A(u_0+v_0)}\), and the native cut weighs \(z=uv^{-1}\) by \(W(z)=e^{\beta z_0}\) up to a common positive convention. Take both center caps \(0<\rho<1/55\); \(z_0=\cos\theta\) on the near cap. Global conjugation invariance of the full Wilson matrix and Pfaffian means the literal leaf \(u_3v_3\) can be replaced in the integral by \(\mathbf u\cdot\mathbf v/3\) (bold imaginary parts), **without removing the sea**. In product Haar variables \(z,v\), set \(u=zv\) and \(X=z_0=u\cdot v\). Exactly
\[
 \frac{\mathbf u\cdot\mathbf v}{3}
 \ge \frac{|\mathbf v|^2}{6}-\frac{1-X}{3}.
\]
Negative contribution is possible only if \(|\mathbf v|\le\rho\), of Haar mass at most \(4/(3\pi54^3)<3\cdot10^{-6}\) since \(\arcsin(1/55)<1/54\). Its leaf modulus is less than \(1/18000\). Its weight \(e^{A(u_0+v_0)}\le e^{2A}\) and sea ratio \(<10\).

For a positive lower contribution, use the whole \(v\)-angle band \([.15,.20]\), of Haar mass \(>.0009\) by \(\sin t\ge t(1-t^2/6)\) and \(\pi<22/7\). There \(\sin t>.149\), and the displayed leaf is \(>.0035\). By the sphere angle triangle inequality for \(u=zv\) and \(A<75\), the indicated staple weight is \(>e^{2A-4}>e^{2A}/64\). The sea ratio \(>.06\) gives an angularly averaged near contribution in units \(W(z)e^{2A}p_{\rm flat}\) of at least
\[
  (.0009)(.0035)(.06)/64-(3\cdot10^{-6})(1/18000)(10)
     >1.28\cdot10^{-9}.
\]
Interpret this pointwise in the class radius after averaging both \(z\)-axis and \(v\) simultaneously by global conjugation. Outside the positive test band and the negative candidate region the leaf is nonnegative.

Map the far cap to the near one by \(u\mapsto-u,\ v\mapsto v\), so the adjoint sea is identical, the leaf changes sign, and the cut has \(W(-z)\le W(z)\). Its staple weight is \(e^{A(-u_0+v_0)}\le e^{A\rho}\) since \(\|u-v\|\le\rho\). The far contribution has modulus at most \(10e^{-118}\) in the same units (use \(A>60\)), negligible versus the strict near margin. Thus the true signed bad-minus-full two-cap correction is strictly negative, and the removed part is strictly positive, for this two-link paired local leaf with the **full original oriented Majorana sea**. It remains a specified frozen exterior and a local pair of color leaves, not the complete propagated BB/current row or an unrestricted signed Ward determinant.

[48-digit original AP sea replay](check_ward_native_paired_two_link_sea.mjs).

## Optional sharper compressed sea margin

Identify the two complementary spin spaces by the \(\gamma_0\) isometry in the same basis at every endpoint. Then \(T=E\otimes(t_0 I+t_1 X)+I\otimes cJ\) tensored with identity on color and two active spins, where \(E\) swaps spatial endpoints, \(X\) swaps the two times, and \(J\) is the antisymmetric time swap. Diagonalizing \(E\) reduces the operator norm to the norm of \(a I+b X+cJ\) with \(a=\pm t_0,\ b=\pm t_1\). Since \(XJ=-JX\), its exact norm is \(\sqrt{a^2+c^2}+|b|\). The same outward coefficients give a uniform strict upper bound \(0.078\) on both native rectangles, and thus the sea bounds strengthen to \(p(u,v)/p_{\rm flat}>.13\) and \(<6\). Reusing the positive and negative Haar bands above improves the near lower margin to \(5.39\cdot10^{-9}\) in the same units.
