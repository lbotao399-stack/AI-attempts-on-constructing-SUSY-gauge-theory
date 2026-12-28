# Removing accidental opposite-chirality pairs in a prescribed bundle

There is a way to obtain the right number of zero modes without finding a self-dual representative. The key is a pointwise variation identity followed by the singular part of the reduced Dirac inverse. Varying just the first order of the eigenvalue could miss a color direction. Iterating on the pointwise identity generates the entire associative color algebra. We use this to put nonzero chiral probes in **each prescribed topology**, including the center-flux cases.

## 1. Smooth result

Let $P$ be a smooth principal bundle of a compact **connected** Lie group $G$ on the flat four-torus. Fix a spin structure, taken antiperiodic on all axes for the application. Let $R$ be a nontrivial irreducible unitary complex representation of $G$. Write
$$
       D_A=i\gamma^\mu\nabla_\mu^{R,A},\qquad
       K_\pm(A)=\ker D_A\cap\Gamma(S_\pm\otimes E_R),\qquad
       n_R=\dim_{\mathbb C}K_+-\dim_{\mathbb C}K_- .
$$
The $\gamma^\mu$ are Hermitian, $D_A$ is self-adjoint, and chirality anticommutes with $D_A$. We use the chirality convention of [Common index](common_index.md). The sign of $i$ in the smooth operator does not affect its kernel. The index $n_R$ is independent of the connection. A **minimal** kernel here means that one of $K_\pm$ vanishes, so its total complex dimension is $|n_R|$.

**Theorem.** Fix any initial connection and any nonempty open ball $O$ in a trivializing chart. Arbitrarily small smooth changes of the connection supported inside $O$ give a minimal kernel. The condition is open. One may do this simultaneously for any finite list of nontrivial irreducibles, before sampling on the lattice. The statement holds with the connection fixed everywhere outside any prescribed smaller closed ball with nonempty interior in $O$.

Only the Lie-algebra action in an arbitrarily small open set is used. Thus the result also holds in the presence of a fixed additional smooth unitary **line** connection. An uncoupled trivial summand on the four-antiperiodic flat torus without such an extra connection has no zero modes by Fourier expansion. In a direct sum with indices of different signs the theorem is applied on each irreducible summand. In general the nullity is then the sum of the **absolute** indices, not the absolute value of their sum.

## 2. A pointwise identity

Work in the affine space of smooth connections differing from the given one by a form supported in the prescribed closed ball. Use the interior $B$ of this ball for variations. The kernels in either chirality have upper semicontinuous dimension. Indeed the graph domains in $L^2$ are the common $H^1$ space, the perturbation is bounded by a constant times the uniform change of the coefficients, and the self-adjoint elliptic operators have compact resolvent. The fixed index then gives the assertion for each chirality from the bound on total nullity.

If the minimal case fails in any open neighborhood, take a connection in that neighborhood realizing the smallest total nullity there, an integer. In a smaller open neighborhood $\mathscr U$ the dimensions are constant and both are positive. At every $A\in\mathscr U$ the kernel vectors can be extended smoothly along any smooth one-parameter variation that stays there for small parameter. In fact a small spectral contour enclosing just zero gives projections of the same finite rank along the variation. Applying them to a fixed kernel basis gives the extensions. This works also in the smooth section topology by the elliptic estimates on Sobolev spaces for the resolvent and its derivatives. The projection preserves chirality.

Let $G_A$ be the inverse of $D_A$ on the orthogonal complement of the kernel, extended by zero on the kernel. Fix $u\in K_+(A)$ and $v\in K_-(A)$. Let $V=i\gamma_\mu\otimes T\,\phi$ be the variation of $D_A$ corresponding in a local frame to a single real test $\phi\in C_c^\infty(B)$ and $T\in dR(\mathfrak g)$ skew Hermitian. Then $V$ is self-adjoint. Differentiating $D_Au=0$ gives
$$
       \langle v,V u\rangle=0,\qquad
       \dot u=-G_A V u\pmod{K_+(A)},\qquad
       \dot v=-G_A V v\pmod{K_-(A)} .                              \tag{1}
$$
Consequently
$$
          v(x)^*(\gamma_\nu\otimes T)u(x)=0
         \quad(x\in B,\ 1\le\nu\le4,\ T\in dR(\mathfrak g)).        \tag{2}
$$
This identity holds for every pair of kernel vectors at every nearby connection, rather than just at a chosen connection or after integrating over $x$.

Here are the two elliptic facts used below. They apply to a smooth connection on a smooth unitary bundle and are purely local.

* A nonzero kernel vector cannot vanish on an open set. One may apply the weak unique continuation theorem for a second-order elliptic inequality with scalar Laplacian principal part (Aronszajn) to $D_A^2$. In smooth local frames the inequality is $|\Delta u|\le C(|\nabla u|+|u|)$ on compact subcharts, componentwise in the sum-of-squares norm. The scalar Carleman estimate is summed over the finite components. Connectedness then gives the assertion. In particular a nonnegative continuous multiplier positive in some open set has strictly positive compression to any nonzero finite-dimensional kernel.
* In the same local frame, off the diagonal the kernel of $G_A$ is smooth and
$$
   G_A(x,y)=\frac{-i\,\gamma\cdot(x-y)\otimes 1}{2\pi^2 |x-y|^4}
                           +o(|x-y|^{-3}).                          \tag{3}
$$
   To see the order and coefficient, the inverse principal symbol is that of $i\gamma\cdot\partial$ composed with $(-\Delta)^{-1}$, whose scalar kernel is $1/(4\pi^2|x-y|^2)$ in this chart. The elliptic parametrix differs from the leading inverse by order $-2$. In dimension four its kernel is $O(|x-y|^{-2})$ off the diagonal locally. For instance on frequencies $|\xi|\asymp2^j$ integrate by parts in the compact annulus to bound the kernel by $C_M2^{2j}(1+2^j|x-y|)^{-M}$ and sum with $M>2$. The kernel projection is smoothing. Equivalently invert $D_A$ plus that projection and subtract the projection, so the same parametrix computes (3). The two leading terms with the arguments exchanged have opposite signs.

## 3. Closure under color multiplication

In the chosen local frame let $\mathcal A$ be the complex vector space of all **constant** color matrices $M$ for which
$$
       v(x)^*(\gamma_\nu\otimes M)u(x)=0                            \tag{4}
$$
for every $A\in\mathscr U$, every $u,v$ as above, every $x\in B$ and every $\nu$. By (2) this contains $dR(\mathfrak g)$. Differentiating (4) at fixed $x$, the kernel components in (1) vanish by (4). The derivative on the row $v^*$ uses $V^*=V$ and $G_A^*=G_A$. Since $\phi$ can have arbitrary support away from $x$ in $B$, after canceling the factor $i$ one obtains, for each $y\ne x$ in $B$,
$$
 \begin{split}
  0={}&v(x)^*(\gamma_\nu\otimes M)G_A(x,y)(\gamma_\mu\otimes T)u(y)\\
      &+v(y)^*(\gamma_\mu\otimes T)G_A(y,x)(\gamma_\nu\otimes M)u(x).
 \end{split}                                                       \tag{5}
$$
Smoothness off the diagonal justifies this pointwise identity. There is no need to differentiate the Green kernel. Take $x-y$ along the positive $\rho$ direction, multiply by the cube of the distance and pass to the limit using (3). Removing the common nonzero constant gives
$$
      v(x)^*\big[
        \gamma_\nu\gamma_\rho\gamma_\mu\otimes MT
          -\gamma_\mu\gamma_\rho\gamma_\nu\otimes TM
                        \big]u(x)=0 .                              \tag{6}
$$

* Take $\nu=\rho$. Both gamma products equal $\gamma_\mu$. This puts $[M,T]$ in $\mathcal A$.
* Take the three indices distinct. The reversed product has the opposite sign. The remaining product on $S_+$ is $\pm\gamma_\sigma$ for the missing index $\sigma$, by the four-dimensional chirality identity. Every $\sigma$ occurs. This puts $\{M,T\}$ in $\mathcal A$.

It follows by addition and induction that $\mathcal A$ contains every positive-length associative word in the represented generators. It contains the identity as well. Indeed for an invariant positive inner product on the compact Lie algebra the negative sum of squares in an orthonormal basis is a scalar by irreducibility. It is positive since $R$ is nontrivial and $G$ connected. The generated unital algebra contains every represented exponential by finite-dimensional closure. The group is generated by exponentials. By Schur orthogonality the complex linear span of the matrices of an irreducible unitary representation is the full endomorphism algebra. Thus $\mathcal A=\operatorname{End}_{\mathbb C} R$.

The four chiral restrictions of $\gamma_\nu$ span $\operatorname{Hom}_{\mathbb C}(S_+,S_-)$ since their Hilbert–Schmidt Gram matrix is $2\,1_4$. Equation (4) therefore forces $u(x)=0$ or $v(x)=0$ at every $x\in B$. A nonzero $u$ is nonzero on some open subset of $B$. This forces the chosen nonzero $v$ to vanish there, contradicting unique continuation. It follows that every open neighborhood contains a minimal connection. Openness was proved above. Finite intersection gives the simultaneous assertion. In fact in the complete smooth space of perturbations supported in a fixed closed ball the countable intersection for **all** nontrivial irreducibles is residual by Baire. There is no simultaneous refinement threshold for an unbounded list of representations.

The anticommutator in the second step of (6) is important. A Lie-algebra spanning argument alone would not work for the adjoint of even $SU(2)$, which has a three-dimensional image inside a nine-dimensional complex endomorphism space. The argument uses the four-dimensional vector–three-form duality on one fixed chirality.

## 4. Sampling a common minimal connection

Here we check the application to the half-overlap at finite spacing. Fix one of the above smooth connections, on the unit torus for convenience. Use all actual edge transports on the $N^4$ mesh with $a=1/N$, in arbitrary orthonormal site frames. Write $D_N$ for the half-overlap, and $\sigma_j$ for increasing singular values counted over $\mathbb C$. At each fixed $j$,
$$
      2N\,\sigma_j(D_N)\longrightarrow \sigma_j(D_A).              \tag{7}
$$
Use the proof of [Smooth spectrum](../smooth_thermal_singular_values.md) and the form bound of [Low modes (2)–(3)](../plaquette_low_mode_count.md), both at the revision of [Start](simple_start.md). Here are the checks, which do not require real color. The forward shifts are unitary in $R$ and the spin transitions are scalar signs. Plaquette matrix errors are $O_R(a^2)$ uniformly. In the expansion of $H_0^*H_0$ for the Wilson matrix $H_0$, commuting the unitary shifts costs this amount in operator norm. The commuting expression is $1+2\sum_{\mu<\nu}L_\mu L_\nu$ with $L_\mu=1-(T_\mu+T_\mu^*)/2$. Each product differs by $O_R(a^2)$ from the positive form $\tfrac14[(1-T_\nu)(1-T_\mu)]^*[(1-T_\nu)(1-T_\mu)]$, by interchanging finitely many shifts. The same estimate holds for $H_0 H_0^*$. Writing $S=|H_0|$, $X=|H_0^*|$, this gives $S,X\ge1-C_R a^2$. Since $2D_N=1+H_0 S^{-1}$, the polar identity
$$
 \tfrac12\sum_\mu\|(1-T_\mu)v\|^2
    =\langle v,[2D_N S D_N^*+1-(S+X)/2]v\rangle
    \le 14\|D_N v\|^2+C_R a^2\|v\|^2                             \tag{8}
$$
uses only normality of $D_N$ and $\|H_0\|\le7$.

For a smooth section $f$ sample $J_N f=a^2 f$ in the chosen frames. Covariant Taylor expansion gives $H_0J_N f=-J_N f+aJ_N(\gamma\cdot\nabla f)+O_f(a^2)$ in the lattice norm, and the opposite first-order sign for the adjoint. It gives $(S^2-1)J_N f=O_f(a^2)$. Functional calculus with the gap then gives $2iN D_N J_N f=J_N(D_A f)+O_f(a)$, and the same consistency for the adjoint of $2iN D_N$. This proves the upper min–max bound by sampling the first $j$ smooth continuum singular vectors. For the lower bound, (8) gives local $H^1$ bounds on the multilinear interpolants of the first $j$ rescaled lattice vectors after smooth localization in bundle charts. Indeed in smooth frames the unitary links differ from identity by $O_R(a)$, the partition-of-unity differences are $O(a)$ and the interpolation derivative is a convex average of edge difference quotients. The piecewise constant rescaling differs in $L^2$ by $O(a)$ by telescoping along cube edges. Chart transitions vary by $O(a)$ on a cube. Rellich compactness thus gives orthonormal strong limits. Test the rescaled images on smooth sections using adjoint consistency. Weak lower semicontinuity bounds the image norm on the entire limiting $j$-space by the subsequential lower limit of $2N\sigma_j$. Continuum min–max proves (7).

The smooth integer comparison in [Common index](common_index.md) applied to the original smooth connection gives $\nu_R(D_N)=n_R$ for all sufficiently large $N$, with the index theorem for $D_A$ in that sign convention. The lattice index is the difference of zero-mode dimensions. One can see this by pairing the nonreal points of the overlap circle by chirality and inserting $1-D_N$ in the chirality trace to kill the eigenvalue one. Thus if the smooth kernel is minimal, $D_N$ has exactly $|n_R|$ zero modes with that chirality and the next singular value is at least $c/N$. This is simultaneous for any fixed finite list. The rescaled kernel isometries are precompact in the above sense, and every subsequential limit is an isometry onto the whole smooth kernel. Therefore if $f\ge0$ is continuous and positive on an open set, its compression to the lattice kernel has smallest eigenvalue bounded below by a fixed positive constant for all sufficiently large $N$, by section 2. This also holds simultaneously for finitely many such tests, which may have disjoint supports.

## 5. Which topologies and which regulator

Take $G=S/Z$, where $S$ is compact simply connected and simple and $Z$ any subgroup of its center. Fix the fluxes and coweight lifts of [Center (2)](center.md#1-background-and-normalization) and any integer $k$. The toral bundle and oriented long-root sphere clutches of Center sections 2–3 give a smooth bundle with
$$
         n_R=\ell_R\big(k-P_{(\ ,\ )}(\lambda)\big)                 \tag{9}
$$
simultaneously for all descended irreducibles. The theorem makes all the requested kernels minimal on **that very bundle**. For an adjoint gluino the complex index is even by the spin quaternionic structure. In particular if the right side vanishes there is a smooth sampled field with **invertible** overlap in that flux. If it is nonzero, all zero modes of the sampled field can be saturated by a single chirality. Choosing four antiperiodic signs poses no further requirement on the flat holonomies of this bundle. One is allowed to perturb away from any special toral or flat connection.

For the direct regulator use periodic $G$ links in site frames with a faithful representation of $G$. Alternatively take lifted $S$ links with a fixed closed center correction $b$ on the faces. In the latter description the disk-over-edge mismatch has the prescribed class. Multiply the lifts by a central one-cochain to realize the prescribed representative. All corrected plaquettes are $O(N^{-2})$ from identity, so for large enough $N$ the gauge weight is strictly positive for either prescription and the adjoint transports are identical for the two lifts. At fixed lattice spacing the index is locally constant near this sample and the next positive singular value stays positive on a neighborhood. On its connected open gap component the overlap is real analytic in the links. A minor realizing this rank is not identically zero, so the set of larger nullity has Haar measure zero on that component. No claim about connectivity of the full admissible domain is needed.

On a simple Lie algebra, all irreducibles in a vectorlike matter representation have indices of the same weak sign in a fixed bundle. Conjugate irreps have the same index. Thus the minimality conclusion also gives the minimal **total** number of kinetic zero modes of this representation before Yukawa or mass mixing. The calculation of an interacting SQCD partition function cannot replace the full mixed Pfaffian by this count.

For the purely chiral local probes and their normalization see [Chiral sectors](simple_chiral.md). [The finite algebra tests](check_minimal_kernel.py) check the four-dimensional identities that lead to (6), color generation in several representations and the polar form in (8). The smooth perturbation theorem and spectral convergence are analytic arguments.
