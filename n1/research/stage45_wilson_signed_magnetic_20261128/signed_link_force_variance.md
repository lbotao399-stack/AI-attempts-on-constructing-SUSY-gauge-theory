# Local compact-link tilt and force variance in the signed Wilson state

Use the original compact SU(2) Wilson action and one adjoint Wilson–Majorana fermion on the periodic gauge lattice with antiperiodic fermion time. Write \(S_W=\sum_p(1-\operatorname{tr}_{\bf2}U_p/2)\), \(\beta=4/g^2\ge1\), and take a homogeneous mass in a fixed compact interval \(J\subset(-1,\infty)\). All lattice sides are at least two. The normalized signed brackets use the original physical partition. The following local identities and bounds have no spatial- or temporal-volume factors.

For a positive oriented link \(e\), let \(X_e^a\) differentiate \(U_e\mapsto e^{sT_a}U_e\), \(T_a=-i\sigma_a/2\), and put
\[
 G_e^a=X_e^a S_W,\qquad x_e=\sum_{p\ni e}\frac12\operatorname{tr}_{\bf2}U_p .
\]
Then the exact signed force-square expectation satisfies
\[
 \left|\langle |G_e|^2\rangle_m-\frac{9}{2\beta}\right|
 \le \frac{C_J}{\beta^2}.\tag{1}
\]
This result includes both spatial and temporal link orientations on the physical logarithmic sequence. It is a signed expectation of a gauge-invariant scalar.

There is also a localized comparison for the exact rotation mark
\[
 \mathcal W_{e,z}(U)=\int_{S^2}\exp\!left[-\beta\big(S_W(U_e\mapsto e^{zT_n}U_e)-S_W(U)\big)\right]d\sigma(n),
 \quad T_n=n^aT_a,
 \tag{2}
\]
with probability surface measure. For real \(z\) this is a nonnegative function of the original compact links. Let \(h\) be a bounded nonnegative gauge-invariant function of spatial links on the same slice as a spatial mark, independent of its marked link. For a temporal mark take \(h\) on its initial slice. For sufficiently small \(|z|\), uniformly in the actual signed state,
\[
 |\langle h\mathcal W_{e,z}\rangle_m-\langle h\rangle_m|
   \le C_J |z|^2\langle h\rangle_m .\tag{3}
\]
For an imaginary \(z\) the action in (2) has its holomorphic trace extension. The same bound then holds with \(|z|^2\). The reference marginal of \(h\) is the positive signed-state spatial slice marginal.

## Exact one-link mark and the Haar identity

Holding the other compact links fixed, the action depends affinely on the unit quaternion of \(U_e\). The scalar part of the resulting staple contraction is \(x_e\); varying on the left by \(e^{zT_n}\) changes this scalar part to \(x_e\cos(z/2)-2n\cdot G_e\sin(z/2)\). This follows by the normalized trace of the product of the rotation and the staple quaternion. Averaging the exponential gives the explicit form
\[
 \mathcal W_{e,z}=e^{\beta x_e(\cos(z/2)-1)}
   \frac{\sinh(2\beta|G_e|\sin(z/2))}{2\beta|G_e|\sin(z/2)},
\]
with limit one for the last factor at zero. Its quadratic coefficient is
\(-\beta x_e/8+\beta^2|G_e|^2/6\). Equivalently, with \(\Delta_e=\sum_a(X_e^a)^2\), one has
\[
 e^{\beta S_W}(-\Delta_e)e^{-\beta S_W}
    =\frac{3\beta}{4}x_e-\beta^2 |G_e|^2 ,\tag{4}
\]
since \(\Delta_e x_e=-3x_e/4\) for a linear quaternion contraction and \(S_W\) differs from \(-x_e\) by a constant in this link. Direct Haar integration by parts moves \(-\Delta_e\) onto the complete original Pfaffian polynomial, before any division by a background Pfaffian. The left Haar change of variables in (2) likewise moves the rotation to that original polynomial, with inverse parameter. A spectator that is independent of \(U_e\) is unchanged. The finite integral is holomorphic in the rotation parameter on each side, so the real Haar identity extends to imaginary parameters. This avoids a contour deformation of the signed coefficient itself.

## Temporal link charge and spatial canonical density

For a temporal link at spatial site \(x\), the exact coherent overlap on that gap contains \(\Gamma(\operatorname{Ad} U_e)\) on the canonical modes at \(x\). Thus the differentiated normalized operator in (4) is the local Fock Casimir \(C_x=-\sum_a Q_x^{a,2}\) at that boundary, where \(Q_x^a=d\Gamma(\operatorname{ad}T_a)\). The overlap description works before gauge fixing and therefore also across the antiperiodic seam. The local exterior algebra of two copies of adjoint spin one contains total spins only zero, one and two. Consequently \(0\le C_x\le6\). In the midpoint representation \(T'=K^{1/2}vF K^{1/2}\) of the actual positive transfer, the local operator is inserted adjacent to \(K\), which commutes with all Fock charges. Its normalized expectation equals \(\operatorname{Tr}_{\rm phys}((T')^{N_t}C_x)/Z_m\).

The finite rotation mark at that boundary is the exact local Fock average \(C_x(z)=\int e^{-zQ_x(n)}d\sigma(n)\). By Schur's lemma its eigenvalue on spin \(j\) is \((2j+1)^{-1}\sum_{s=-j}^{j} e^{isz}\). For real \(z\) it lies between \(1-z^2\) and one by \(1-\cos y\le y^2/2\) and \(j(j+1)\le6\). For \(z=i\eta\) it lies between one and \(\cosh(2\eta)\). For a spatial-link spectator \(h\) on the initial slice, the normalized slice mark in the usual transfer representation is \(h F^{1/2}C_x(z)F^{-1/2}\). The norms of the half-conjugates of the local quadratic charges are uniform, by the canonical linear half-conjugation bound. Expanding the averaged exponential cancels the first-order term in \(z\), and therefore \(\|F^{1/2}(C_x(z)-I)F^{-1/2}\|\le C_J|z|^2\). Since \(h\) is a nonnegative scalar multiplication, take its two square roots on each side of the normalized perturbation under the positive thermal trace to obtain (3). In the absence of a spectator the sharper exact character bounds also apply.

For a spatial link at its slice, (4) instead inserts \(F^{-1/2}(-\Delta_e F)F^{-1/2}\). This normalized second derivative is bounded uniformly. The finite Haar rotation mark with link-independent spectator is the normalized slice multiplication by the sphere average of \(F^{-1/2} F(U_e\mapsto e^{-zT_n}U_e)F^{-1/2}\), with all other links unchanged. The following elementary analytic bound gives both claims.

Write \(F=L N(B)L^\dagger\), \(L=e^{-c^T A c/2}\), and \(N(B)=\det B\,\Gamma(B^{-1})\). Rotate one spatial bond in the complex parameter \(z\) near zero; both \(A(z)-A(0)\) and \(B(z)-B(0)\) have fixed endpoint support and norm \(O(|z|)\). The eigenvalues of \(B(0)\) lie in a fixed strictly positive interval given \(J\). Put \(R(z)=B(0)^{-1/2}B(z)B(0)^{-1/2}\). Then \(R(z)-I\) is supported on both sides on the fixed-dimensional span of \(B(0)^{-1/2}\) applied to the endpoint columns. In a disk of fixed radius, \(R\) and its inverse are bounded there and equal identity on the orthogonal complement. The relative middle Fock density is exactly \(\det R\,\Gamma(R^{-1})\), with a uniform bound because the nonidentity block acts only on a fixed finite-dimensional exterior algebra. The normalized congruence \(F(0)^{-1/2}L(0)N(B(0))^{1/2}\) is unitary. The change in the quadratic pairing exponent is supported at the endpoints, commutes with the original even annihilation exponent, and has half-conjugated size \(O_J(|z|)\). Its creation adjoint is continued by the holomorphic reflection \(L(\bar z)^\dagger\). This gives a uniform holomorphic bound for \(F(0)^{-1/2}F(z)F(0)^{-1/2}\). Cauchy's estimate implies the uniform second derivative bound. Its sphere average has no first-order term because \(\int n\,d\sigma=0\), giving norm difference \(O_J(|z|^2)\) from identity. This proves the spatial case of (3) by the same positive slice trace.


## Joint comparison on one slice or boundary

For a finite set of spatial links in one slice, rotate all selected variables simultaneously in (2), with independent sphere directions and small parameters \(z_e\). The corresponding relative spatial density is obtained by applying the averaging maps \(\mathcal A_e F(U)=\int F(U_e\mapsto e^{-z_e T_n}U_e)d\sigma(n)\). For real parameters these maps preserve pointwise Loewner order, and the single-link bound gave \((1-C_J z_e^2)F\preceq\mathcal A_e F\preceq(1+C_J z_e^2)F\) for all spatial configurations. Applying the positive maps successively bounds their product between the products of those scalar factors times \(F\). The same relative inequalities hold in the actual signed thermal functional tested against any nonnegative gauge-invariant spatial slice function independent of the selected variables. If no plaquette contains two selected links, the simultaneous real action mark is exactly the product of their individual \(\mathcal W_{e,z_e}\). This yields a joint cost \(\exp(C_J\sum_e z_e^2)\) without an extensive mass penalty.

For temporal links at distinct spatial sites on one gap, simultaneous rotations instead insert the commuting product \(\prod_x C_x(z_x)\) at the midpoint. Without a spectator its normalized signed expectation lies between \(\prod_x(1-z_x^2)\) and one for small real \(z_x\), and between one and \(\prod_x\cosh(2\eta_x)\) at imaginary parameters. With an initial-slice nonnegative spectator the norm of the half-conjugated product minus identity is bounded by \(\exp(C_J\sum_x |z_x|^2)-1\), by expanding in the factors \(C_x(z_x)-I\) in their fixed order. Thus the same relative test bound holds jointly. A product of individual marks again agrees with the simultaneous action variation whenever no affected plaquette shares two selected temporal links.

## Leading force variance in the original state

Take the normalized expectation of (4). Its right counterpart after Haar differentiation is a bounded Fock Casimir in the temporal case and a uniformly bounded normalized Fock second derivative in the spatial case. Consequently
\[
 \left|\beta^2\langle |G_e|^2\rangle_m -\frac{3\beta}{4}\langle x_e\rangle_m\right|\le C_J .
\]
Every original plaquette price has signed expectation \(O_J(1/\beta)\). For a temporal plaquette use the exact [electric irrep first-moment comparison][spectrum]. For a spatial orientation lower its Wilson coefficient by half at one slice and apply Schatten Hölder to the positive spatial multiplication mark. The full-volume partition ratio in this bound is at most \(e^{C_J V}\): the physical Fock vacuum compression gives the lower comparison to pure gauge, the Wilson norm gives the upper comparison, and the auxiliary pure-gauge anisotropy is bounded by rotating to a transfer in that plaquette plane, using \(a_\nu(\beta/2)\le4a_\nu(\beta)\). Hölder cancels the temporal volume and translation within the spatial plane gives the one-plaquette estimate. There are six incident plaquettes for each link, so \(\langle x_e\rangle_m=6+O_J(1/\beta)\). This proves (1). Neither the exact rotation identity nor its positive pointwise mark asserts a positive joint probability law for all gauge variables in the signed path integral. In particular these results do not bound an individual transverse electric angular momentum using the bounded Gauss charge.

[spectrum]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/202
