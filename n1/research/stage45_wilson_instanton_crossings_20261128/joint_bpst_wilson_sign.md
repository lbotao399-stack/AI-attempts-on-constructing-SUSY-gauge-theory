# A localized BPST negative-Pfaffian family on the logarithmic Wilson trajectory

Fix \(\rho>0\). Use an auxiliary geometric spacing \(h\to0\) for isotropic lattices of period \(R=Nh\to\infty\), with periodic gauge links, antiperiodic fermion time, and
\[
 R^{-2}=o(h).
 \tag{1}
\]
For any fixed \(\alpha\) with
\[
 \frac4{5\rho^2}<\alpha<\frac{12}{5\rho^2},
 \tag{2}
\]
there are compact fundamental \(SU(2)\) links for which the original oriented adjoint Wilson–Majorana Pfaffian is negative at the **exact** bare mass \(-\alpha h^2\), for all sufficiently small \(h\) along this joint limit. Their fundamental plaquette curvature is \(O(h^2)\), every plaquette trace is positive, and
\[
 \sum_p\left(1-\frac12\operatorname{tr}_{\mathbf 2}U_p\right)
 =2\pi^2+O(h)+O(R^{-4}).
 \tag{3}
\]
In particular, given any \(K,\alpha>0\), pick \(\rho^2=8/(5\alpha)\) and take \(h=g_N=\sqrt{K/\log N}\). This meets (1) and (2) for all sufficiently large \(N\). The Yang–Mills action factor with \(\beta=4/g_N^2\) has exponent \(8\pi^2/g_N^2+o(g_N^{-2})\). The lattice Dirac smallest singular value is bounded below by a positive constant times \(h^2\) at this mass. The final section also gives a fixed-radius construction with \(O(h^{-4})\) nonidentity links and action as close to \(2\pi^2\) as prescribed. These are pointwise negative-sign constructions and action evaluations.

## The two BPST Wilson shifts

Use \(T_a=-i\sigma_a/2\), \(\eta_{aij}=\epsilon_{aij}\), \(\eta_{ai4}=\delta_{ai}\), \(\eta_{a4i}=-\delta_{ai}\). Put \(d=r^2+\rho^2\) and \(f=\rho^2/d^2\). The regular gauge BPST connection is \(A_\mu^a=2\eta_{a\mu\nu}x_\nu/d\) with curvature \(F_{\mu\nu}^a=-4f\eta_{a\mu\nu}\). Use the Weyl operator \(D_4-i\sum_{j=1}^3\sigma_jD_j\) on the active chirality. Its two complex pairs are
\[
 \lambda_0^a=f\sigma_a\xi,\qquad
 \lambda_1^a=f\sigma_a X\zeta,\qquad X=x_4 I+i\sum_{j=1}^3x_j\sigma_j,
 \tag{4}
\]
with independent \(\xi,\zeta\in\mathbb C^2\). The identity \(X^\dagger X=r^2I\) and odd cross integral give orthogonality. The Weyl equation for the second pair follows from the first and \(\sigma_a+\sum_j\sigma_j\sigma_a\sigma_j=0\). For both pairs,
\[
 -\sum_\mu D_\mu^2\lambda_k=16f\lambda_k.
\]
Indeed \(\sum_\mu x_\mu A_\mu=\sum_\mu\partial_\mu A_\mu=0\), \(\sum_\mu A_\mu^aA_\mu^b=4r^2\delta_{ab}/d^2\), and \(\sum_a\operatorname{ad}(T_a)^2=-2I\) on the color adjoint. The ordinary radial Laplacian on \(f\) is \((24r^2/d^2-16/d)f\). This gives the equation for \(\lambda_0\), and the extra derivative of \(X\) cancels between the radial and gauge contributions. These Pauli identities, including signs, are replayed by [the exact coefficient check](verify_bpst_coefficients.py).

The full \(L^2(\mathbb R^4)\) Dirac kernel consists of these four modes. One way to see the bound on its dimension is conformal extension to the smooth charge-one instanton bundle on the round \(S^4\). If \(\Omega^2 dx^2\) is the round metric, conformal covariance takes an \(L^2\) flat zero mode to \(\Omega^{-3/2}\lambda\) which is \(L^2\) in the round metric, since its round squared norm uses weight \(\Omega\) in flat coordinates. The missing point is removable weakly by testing with a cutoff whose gradient has \(L^2\) norm \(O(\varepsilon)\) in a radius-\(\varepsilon\) annulus, and then using elliptic regularity. The opposite chirality has no kernel on the sphere by the chiral Weitzenböck identity, positive scalar curvature and self-duality. The adjoint index of the charge-one bundle is four in absolute value, since the adjoint SU(2) trace index is four times the defining one and the round sphere has zero degree-four \(\widehat A\) genus. The four displayed flat modes are nonzero and independent, so they exhaust the kernel. The chirality eigenvalue of this kernel under \(\Gamma\) is denoted \(\epsilon_\Gamma\in\{1,-1\}\).

Write \(W_c=-\tfrac12\sum D_\mu^2\). On the kernel, the orthogonally compressed \(W_c\) is scalar on each pair in (4). Its two eigenvalues are
\[
 w_0=\frac{12}{5\rho^2},\qquad w_1=\frac4{5\rho^2}.
 \tag{5}
\]
For \(k=0,1\) the ratio is \(8\int f^3 r^{2k}\,dx/\int f^2 r^{2k}\,dx\), given by the elementary radial beta integrals. The crossed term for \(W_c\) still integrates an odd function.

## Gluing and lattice sampling

On the centered torus of period \(R\), use the regular BPST gauge on \(r<R/4\) and the usual singular-gauge trivialization outside \(r>R/8\). Put \(g=X/r\). Direct Pauli multiplication gives \(A^{\rm reg}=-(r^2/d)(dg)g^{-1}\). The gauge change \(A^{\rm sing}=g^{-1}A^{\rm reg}g+g^{-1}dg\) therefore gives \(A^{\rm sing}=(\rho^2/d)g^{-1}dg\), with \(O(r^{-3})\) decay. This is the degree-one clutch on the overlap, with its sign determined by the orientation convention. Outside \(r>R/8\) smoothly multiply the singular-gauge BPST connection by a scalar cutoff equal to one for \(r\le R/4\) and zero before \(r=R/3\). This defines a smooth connection on the clutched bundle which is BPST on every fixed compact set for large \(R\) and flat in the selected trivialization near the seams. In the exterior chart its connection is \(O(r^{-3})\), uniformly in \(R\), with the same derivative decay on the cutoff annulus. Parallel transportation along lattice edges defines compact links once frames are chosen at lattice sites. Individual frames need no global smooth choice. The discrete fermion covariant shift \(T_\mu^A\) transports the field at \(x+h\hat\mu\) back to \(x\), with the temporal fermion sign when wrapping. This gives the standard continuum derivative \(D_\mu\) in the above convention.

Write the massless dimensionless Wilson operator \(D_h^A(0)=A_h+W_h\), with \(A_h=\frac12\sum_\mu\gamma_\mu(T_\mu^A-(T_\mu^A)^\dagger)\) skew-adjoint and
\[
 W_h=\sum_\mu\bigl(I-\tfrac12(T_\mu^A+(T_\mu^A)^\dagger)\bigr),\qquad
 \langle v,W_hv\rangle=\tfrac12\sum_\mu\|(T_\mu^A-I)v\|_2^2.
\]
Let \(H_h(\tau)=\Gamma D_h^A(-\tau h^2)\), the Hermitian Wilson operator at scaled mass parameter \(\tau\). The lattice norms use the counting measure \(h^4\sum_x\). On smooth sampled sections, covariant Taylor expansion along edges gives \(A_h=h\slashed D+O(h^3)\) and \(W_h=h^2 W_c+O(h^3)\), in these norms for the sections used below. Specifically, for a BPST zero mode \(u\) choose a smooth scalar cutoff \(u_R\) agreeing with \(u\) up to \(r=R/16\) and vanishing by \(r=R/8\), within the exact BPST chart. Its third covariant derivatives are bounded pointwise by \(C(1+r)^{-6}\), uniformly in \(R\), using the slower \(r^{-3}\) decay from (4). The Taylor remainders are thus \(O(h^3)\) uniformly in the lattice norm. The norm of the sampled \(\slashed D u_R\) is \(O(R^{-2})\), since it is \(O(R^{-4})\) on a radius-\(R\) annulus. Lattice sampling of \(u_R\) and \(W_c u_R\) converges to their full BPST counterparts in \(L^2\) after interpolation, by local smooth convergence and the uniform decay tails. Fixed compactly supported smooth correctors have the same Taylor estimates.

## Uniform exterior resolvent and compactness

Consider lattice eigenvectors \(\psi_h\) of norm one for
\[
 H_h(\tau_h)\psi_h=h^2 e_h\psi_h,
\]
where \(0\le\tau_h\le C\) and either \(e_h=0\) or \(|e_h|\le\tau_h/4\). Their equation is \((D_h^A(-\tau_h h^2)/h-e_h h\Gamma)\psi_h=0\). The real part of its unscaled version and the Wilson form imply \(\sum_\mu\|(T_\mu^A-I)\psi_h/h\|_2^2\le2(\tau_h+|e_h|)\). On compact regular-gauge subdomains the ordinary discrete gradients are consequently bounded as well. Local discrete Rellich compactness gives a subsequence converging strongly in \(L^2\) on every compact subdomain. For instance use multilinear lattice interpolation and the locally uniform discrete-to-continuum \(H^1\) bound. Testing against compactly supported smooth spinors and using the first-order consistency of \(D_h^A/h\) shows that the limit is an \(L^2\) BPST zero mode. A priori the limit could lose norm at infinity.

The free resolvent prevents this loss. For a centered dimensionless free lattice momentum \(k\), put \(w=\sum(1-\cos k_\mu)\) and \(s^2=\sum\sin^2 k_\mu\). The eigenvalues of the free Hermitian Wilson symbol are the two signs of \(b(k)=\sqrt{(w-\tau_h h^2)^2+s^2}\). Since \(w^2+s^2\ge2w\), for bounded \(\tau_h\) and small \(h\),
\[
 b(k)^2\ge w+\tau_h^2h^4\ge 2|k|^2/\pi^2+\tau_h^2h^4.
\]
Subtracting \(e_hh^2\) reduces its magnitude by at most a quarter. Antiperiodic time gives \(|k|\ge\pi h/R\). If \(G_h\) denotes the inverse of \(D_h^0(-\tau_h h^2)/h-e_h h\Gamma\), the symbol therefore gives
\[
 \|\nabla_hG_h^*\|_{2\to2}+R^{-1}\|G_h^*\|_{2\to2}\le C.
\]
The discrete Sobolev estimate \(\|v\|_{4}\le C(\|\nabla_hv\|_2+R^{-1}\|v\|_2)\) holds uniformly, by interpolation on the torus and scaling the continuum Sobolev inequality. A temporal antiperiodic field can first be extended periodically to double the period by its signed copy. Duality gives \(\|G_h\|_{4/3\to2}\le C\).

Use the exterior singular gauge and a scalar \(\chi_L\) equal to zero for \(r\le L\), one for \(r\ge2L\). For fixed large \(L\) it is a globally defined cutoff section in the exterior trivialization, extended by zero in the core. The difference between the free and covariant operators divided by \(h\) on its support has shifted multiplication coefficients bounded by \(C r^{-3}\). Their \(\ell_h^4\) norm tends to zero as \(L\to\infty\), uniformly in the joint limit. The commutator of the divided covariant operator with \(\chi_L\) is supported on \(L/2\le r\le3L\) and bounded in \(\ell_h^{4/3}\) by \(C\|\psi_h\|_{2,\{L/2\le r\le3L\}}\): each shifted cutoff difference divided by \(h\) is \(O(L^{-1})\), canceled by the annulus volume to the power \(1/4\). Applying the free resolvent and absorbing the small coefficient gives
\[
 \|\chi_L\psi_h\|_2\le C\|\psi_h\|_{2,\{L/2\le r\le3L\}}. \tag{6}
\]
Taking the subsequence limit at fixed \(L\) and then \(L\to\infty\) gives tightness. The local limit thus has full norm one. The same argument preserves orthogonality of any fixed number of orthonormal eigenvectors, including those of different eigenvalues. No lower bound on a nonzero continuum torus Dirac eigenvalue is used.

## Limiting effective spectrum and the Pfaffian sign

Pass to a subsequence with \(\tau_h\to\tau\), \(e_h\to e\) in the above ranges. Let \(\psi\) be the full-norm BPST limit. Test the unscaled eigenvalue equation against each sampled cut zero mode \(u_R\), use the adjoint Wilson expansion and divide by \(h^2\). By (1) the error from the cut Dirac derivative is \(O(R^{-2}/h)=o(1)\). Using the strong limits just proved gives
\[
 \langle (W_c-\tau)u,\psi\rangle=e\langle u,\Gamma\psi\rangle.
 \tag{7}
\]
In particular every limiting scaled zero mass \(\tau\) is one of \(w_0,w_1\). For subgap eigenvalues (7) forces \(e=\epsilon_\Gamma(w_j-\tau)\), and the limiting eigenvector lies in the corresponding two-dimensional pair when the two values are distinct.

To prove existence of lattice eigenvalues at the smaller shift, one must correct the component of \(W_c u\) perpendicular to the flat kernel. Let \(u\) be a unit vector in the \(w_1\) pair. Then \((W_c-w_1)u\) is orthogonal to the full flat kernel. The regular-gauge flat \(\slashed D\) is skew-adjoint on the usual first Sobolev domain because its gauge coefficient is bounded, and compact smooth sections are a core. Thus the closure of the range on compact smooth sections is the orthogonal complement of its kernel. For any fixed \(\delta>0\), choose one compact smooth \(v\) with
\[
 \|\slashed D v+(W_c-w_1)u\|_2<\delta.
\]
No bounded inverse of the massless continuum operator is required. For fixed \(v\), the sampled improved quasimode \(u_R+h v\) has residual at energy \(h^2 \epsilon_\Gamma(w_1-\tau)\) bounded by \((\delta+o(1))h^2\). This follows directly from the above Wilson expansion and (1). For an orthonormal basis of the two-dimensional pair choose a corrector for each basis vector. Their Gram matrix tends to identity and the residual bound is uniform on the span up to a fixed dimension-two constant. The spectral theorem then gives at least two lattice eigenvalues in any fixed small window of order \(h^2\) about that energy, for small enough \(h\).

Choose \(\varepsilon>0\) small with \(t_-=w_1-\varepsilon>0\), \(t_+=w_1+\varepsilon<\alpha\), and a window radius \(a\) with \(\varepsilon<a<t_-/4\) and \(a<w_0-t_+\). On the whole mass interval \([t_-,t_+]\), no eigenvalue lies exactly at either boundary \(\pm a h^2\) for sufficiently small \(h\), by (6)–(7) and compactness. At most two eigenvalues counting complex multiplicity can lie in the window, since any three orthonormal eigenvectors would have three orthonormal limits in the same two-dimensional \(w_1\) pair. The quasimodes at \(t_-,t_+\) give exactly two eigenvalues within it at each endpoint, of opposite signs between the endpoints. The number of negative eigenvalues of \(H_h\) therefore changes by exactly two in absolute value. No zero occurs between mass parameters \(0,t_-\) or \(t_+,\alpha\) for sufficiently small \(h\), because any sequence of zeros there would contradict (7).

For the sign orientation, let \(C\) be the unitary skew charge matrix so that \(C D_h^A\) is skew for the real adjoint shifts and \(C\Gamma=\Gamma^T C\). Then \(B=C\Gamma\) is unitary skew, \(C D_h^A=B H_h\), and \(B^{-1}\) followed by complex conjugation commutes with \(H_h\) and squares to minus identity. An orthonormal eigenbasis in Kramers pairs is a skew basis for \(B\); the ratio \(\operatorname{Pf}(B H_h)/\operatorname{Pf}(B)\) is the product of one real eigenvalue per pair. Thus changing the negative inertia by two flips the oriented Pfaffian. At nonnegative bare mass its sign is positive whenever it is nonzero, by accretivity and continuation from large positive mass. The absence of a zero at \(\tau=0\) follows from (7). This calibrates the sign before the smaller Wilson shift and proves negativity at \(-\alpha h^2\). At \(\tau=\alpha\), (7) likewise excludes any sequence of eigenvalues with \(e_h\to0\). Thus \(\sigma_{\min}(D_h^A(-\alpha h^2))\ge c h^2\) for some \(c>0\), since \(\Gamma\) is unitary and the Hermitian singular values equal the absolute eigenvalues.

## Fundamental curvature and action

Every small plaquette can be computed in a smooth local frame, using the regular core, the singular exterior, and their overlap. Uniformly on the exterior, \(|F|\le C(1+r)^{-4}\) and its first derivative is bounded by \(C(1+r)^{-5}\), including the cutoff annulus. The regular core satisfies the same bounds. Expanding parallel transport around a square gives quaternion vector \(h^2F_{\mu\nu}^a/2+O(h^3(1+r)^{-5})\), up to the orientation sign. One can see the remainder by differentiating the rectangular holonomy as one side expands, integrating the conjugated curvature, and bounding the change in curvature and its parallel conjugations across the square. Consequently the Wilson price is
\[
 \frac{h^4}{8}|F_{\mu\nu}(x)|^2+O(h^5(1+r)^{-9}),
\]
and its summed error is \(O(h)\). The Riemann sum for the curvature squared has the same error because its first derivatives are integrably bounded. The removal of the exterior BPST tail and the curvature of the cutoff annulus each cost \(O(R^{-4})\) in the continuum action. Finally \(\sum_{\mu<\nu}|F_{\mu\nu}|^2=96 f^2\) and \(\int_{\mathbb R^4}f^2=\pi^2/6\), proving (3). The argument also gives the maximum fundamental plaquette curvature bound and hence positive traces.


## Fixed-support version

For a fixed large cutoff radius \(L\), glue the BPST regular and singular gauges on \(\mathbb R^4\) and cut the singular connection to zero by radius \(2L\), using a smooth scalar multiplier equal to one up to radius \(L\). The same core, exterior and overlap estimates as above apply. In the exterior frame the connection is now exactly zero for \(r\ge2L\). Its smooth compactification belongs to the same degree-one bundle on \(S^4\), with the exterior frame smooth at the missing point. In the round metric the difference from BPST is bounded in supremum norm by \(C/L\): a covector norm gains \(\Omega^{-1}=O(r^2)\) and the singular original potential is \(O(r^{-3})\). Consequently the two spherical twisted Dirac operators differ by a bounded zeroth-order operator of size \(O(L^{-1})\) on their common first Sobolev domain.

The round BPST kernel has dimension four and is separated from the rest of the spherical spectrum. Fix a circle inside that nonzero spectral gap. The resolvent identity shows that the spectral projections for the uncut and cutoff spherical operators differ in \(L^2\to H^1\) norm by \(O(L^{-1})\). Indeed, the uncut resolvent is bounded from \(L^2\) to its first Sobolev graph domain uniformly on that circle, while the cutoff resolvent is bounded in \(L^2\) by Neumann comparison. Their finite spectral ranks agree for large \(L\). The unchanged adjoint index four forces all four enclosed eigenvalues of the cut operator to be zero and of the active chirality. The round-to-flat conformal pullback identifies this kernel with the entire flat \(L^2\) kernel. In one direction removability at the missing point was proved above. In the other, smooth spherical spinors pull back to flat spinors of size \(O_L(r^{-3})\), hence square integrable. Their flat covariant derivatives of order \(k\) are \(O_L(r^{-3-k})\) in the flat exterior gauge. This follows by writing the spherical spinor in smooth coordinates near the missing point and differentiating the conformal factor \(\Omega^{3/2}\), the spin-frame rotation and the inversion coordinates.

The cut flat zero modes approach the BPST zero modes in \(L^2(\mathbb R^4)\) under this identification. The pullback squared norm on the sphere has weight \(\Omega^{-1}=O(\operatorname{dist}(x,\mathrm{north})^{-2})\), bounded by the first Sobolev norm via local four-dimensional Hardy and a smooth partition of unity. Thus the projection convergence in spherical \(H^1\) gives convergence of each of the four basis modes in the flat norm. Orthonormalize in the flat norm, whose Gram matrix also converges. The Wilson form on any flat Dirac kernel equals one half of the negative curvature endomorphism in the flat Weitzenböck identity. The curvature difference from BPST is supported at \(r\ge L\) and bounded in flat supremum norm by \(C L^{-4}\). Together with the strong mode convergence, this proves convergence of the compressed Wilson matrices to (5). They have two double eigenvalues near those of (5), because the real adjoint spin-charge antiunitary preserves the chiral kernel and the spin-scalar covariant Laplacian.

Fix \(L\) so large that \(\alpha\) lies strictly between the two cut Wilson shifts. Embed the cutoff connection in each sufficiently large torus by using its flat exterior chart around the entire complement of the core, with antiperiodicity only in the fermion spin structure. The joint spectral proof above applies with these four flat zero modes. Their cutoff error on the radius-\(R\) annulus is \(O_L(R^{-2})\); the local Rellich step now converges to the fixed cut flat connection, and the exterior resolvent argument still applies, with connection zero outside the fixed ball. It follows that the full negative-sign and positive-gap conclusion holds at \(-\alpha h^2\). All links can be chosen identity outside a radius-\(2L+O(h)\) ball. At fixed \(L\), the number of nonidentity links is therefore \(O_L(h^{-4})\), and their total unweighted action is \(2\pi^2+O_\rho(L^{-4})+O_L(h)\). Given any prescribed action excess, one can choose \(L\) once to meet it for all sufficiently small \(h\). If the cutoff radius is allowed to grow arbitrarily slowly along the joint sequence, a diagonal selection among such fixed-radius sequences gives total action tending to \(2\pi^2\) as well.

## Prior calculations

The supersymmetric and superconformal adjoint zero modes of the continuum instanton are classical. Earlier work numerically studied Wilson spectral flow in smooth instanton backgrounds and adjoint low modes as probes of Yang–Mills topology. Here the Pauli and radial calculation specifies the two adjoint Wilson shifts, and the exterior resolvent and compactness show why they determine the oriented sign in the stated joint limit. [Edwards, Heller and Narayanan](https://arxiv.org/abs/hep-lat/9801015) · [González-Arroyo and Kirchner](https://arxiv.org/abs/hep-lat/0507036) · [García Pérez, González-Arroyo and Sastre](https://arxiv.org/abs/0710.0455)
