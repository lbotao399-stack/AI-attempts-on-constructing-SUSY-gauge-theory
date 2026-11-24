# Local color screening on the physical Wilson transfer

Use the [actual thermal Wilson transfer](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md), $T=(vF)^{1/2}K(vF)^{1/2}$, with the spatial Wilson weight $v$, canonical Majorana Fock density $F$, and the product $K$ of the electric convolutions. The physical trace is $Z_T=(2\kappa)^{6V}Z_m$. Let $T_{\rm static}$ act on gauge-invariant states after tensoring the kinematic space with the real adjoint representation at a single spatial site $x$ (complexified on the Hilbert space). All its degrees remain present. We take finite spatial volume, $\beta>0$, and $|m|\le1/2592$.

## Both color-frame form comparisons fail on the actual sectors

Allow any measurable gauge-only orthonormal frame of three colors $e_i(U)$ at $x$, defined almost everywhere, covariant under spatial vertex gauge transformations. This includes frames selected by the polar decomposition of locally transported plaquette vectors when defined almost everywhere. Taking coordinates in it gives a unitary $W$ from the adjoint-static space to three copies of the physical space. Neither inequality
$$
 T_{\rm static}\le C W^*T_{\rm phys}^{\oplus3} W,
 \qquad W^*T_{\rm phys}^{\oplus3} W\le C T_{\rm static}              \tag{1}
$$
holds with any finite $C$, even on a single finite lattice where the frame is defined almost everywhere. The result includes frames using all spatial links. The frame acts only on the external index, so it intertwines multiplication by $(vF)^{1/2}$ and its finite-volume inverse. Each comparison reduces exactly to the corresponding one with $K$.

On one link the convolution eigenvalue at representation dimension $d$ is $\lambda_d=2I_d(\beta)/\beta>0$. Its square root has an $L^2$ convolution kernel since $\sum_{d\ge1} d^2\lambda_d=k_\beta(I)<\infty$ by the Wilson character expansion. The same holds for the finite product. Translation is strongly continuous in $L^2$, so Cauchy–Schwarz for convolution shows that $K^{1/2}$ maps every kinematic $L^2$ section into a continuous section. This remains true on both invariant subspaces. For positive operators $XX^*\le CYY^*$, one has $\operatorname{Ran}X\subset\operatorname{Ran}Y$: the rule $Y^*u\mapsto X^*u$ is bounded by $\sqrt C$ on its domain and extends boundedly to its closure, then by zero on its orthogonal complement. Taking the adjoint proves the range inclusion.

The second comparison in (1) would imply $\operatorname{Ran}(W^* K_{\rm phys}^{1/2,\oplus3})\subset\operatorname{Ran} K_{\rm static}^{1/2}$. Apply this to a gauge-independent Fock vacuum in each of the three physical copies. It is an electric eigenvector of positive eigenvalue. Its image under $W^*$ is $e_i(U)$ tensored with that vacuum, so every frame vector would have a continuous representative.

The first comparison in (1) would imply $\operatorname{Ran}(W K_{\rm static}^{1/2})\subset\operatorname{Ran} K_{\rm phys}^{1/2,\oplus3}$. Take the gauge-independent static singlet formed by contracting the three external basis colors with the corresponding one-gluino Fock states at $x$ in one coherent spin. It too is an electric eigenvector of positive eigenvalue. Its image under $W$, projected on each one-gluino Fock basis state, gives precisely the frame's coordinate entries. They again have continuous representatives.

A continuous representative is orthonormal everywhere, by full support of spatial Haar. For each fixed vertex transformation its covariance extends from Haar-almost everywhere to every configuration by continuity. At the configuration having identity on every spatial link, constant simultaneous vertex rotations fix the gauge configuration. Its three orthonormal vectors at $x$ would then each be fixed by every adjoint rotation. The adjoint has no nonzero such vector. This proves both failures in (1), including when a frame's defining formula has an arbitrary prescription on degenerate plaquettes.

There is also an explicit obstruction to controlling the cost of a bounded plaquette character by electric Casimir domination. Choose a simple four-edge spatial square $\gamma$ and the normalized Haar characters $\chi_j(U_\gamma)$ of spin $j\ge1$. They are physical spatial wave functions after tensoring with the gauge-singlet Fock vacuum. Different spins are orthonormal by Haar integration. They are eigenfunctions of $K$ with eigenvalues $\lambda_{2j+1}^4\lambda_1^{E-4}$ for $E$ spatial links. Fusion gives $\chi_1\chi_j=\chi_{j-1}+\chi_j+\chi_{j+1}$. Consequently multiplication by the bounded physical plaquette character $M_{\chi_1}$ obeys
$$
 \frac{\|K^{1/2} M_{\chi_1}\chi_j\|^2}{\|K^{1/2}\chi_j\|^2}
 \ge \left(\frac{I_{d-2}(\beta)}{I_d(\beta)}\right)^4
 \ge \left(\frac{4d(d-1)}{\beta^2}\right)^4,
 \qquad d=2j+1 .                                                       \tag{2}
$$
The final inequality follows term by term from the positive power series for $I_d$ since $(d+k)(d+k-1)\ge d(d-1)$. It holds for each fixed positive $\beta$, however large. This failure occurs on actual physical spin networks.

## Exactly which finite local CAR sectors admit screening

The six coherent modes at $x$ are two copies of spin one. One copy's full exterior Fock representation is $2V_0\oplus2V_1$, where $V_j$ is spin $j$. The full 64-dimensional local fiber, and the same fiber tensored with the static color, have multiplicities
$$
 \mathcal F_x=8V_0\oplus12V_1\oplus4V_2,\qquad
 \mathcal F_x\otimes V_1=12V_0\oplus24V_1\oplus16V_2\oplus4V_3 .
$$
Thus a family of local, gauge-independent CAR intertwiners cannot isometrically screen the whole charged site into any finite number of uncharged copies. Spin three is absent in every target. This spin really occurs in the physical static Hilbert space: take one local constant spin-three Fock-plus-static multiplet and contract it with the degree-three symmetric traceless tensor power of the adjoint vector of a spatial loop based at $x$. The latter is a nonzero square-integrable gauge-covariant spin-three section (take a loop with noncentral holonomy). All other Fock sites can be in the vacuum.

There is an explicit positive bound for the remaining screened part. Let $P$ project on the local total spins $0,1,2$ in $\mathcal F_x\otimes V_1$. The multiplicities above give a constant local CAR partial isometry $J$ into four uncharged local Fock copies, intertwining the vertex gauge representations and satisfying $J^*J=P$. Extend by the other Fock and gauge identities (using a site-first CAR ordering). Both $P$ and $J$ commute with the electric factors on the full spaces in their respective source and target.

Use the transfer in its equivalent form $L=K^{1/2}vF K^{1/2}$, whose positive spectrum equals that of $T$ separately on each sector. The single-mode bound $C_\kappa=4\sqrt{7+1/2592}$ of the [canonical transfer](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md) controls both $F^{1/2}cF^{-1/2}$ and $F^{1/2}c^\dagger F^{-1/2}$. For any local Hermitian Majorana unitary $c+c^\dagger$ or $i(c-c^\dagger)$ this costs at most $2C_\kappa$. Each of the twelve blocks of $J^*$ between the four copy and three external components has norm at most one and is a matrix on the 64-dimensional site Fock space. The products of ordered subsets of its twelve Majorana unitaries are an orthonormal matrix basis in normalized Hilbert–Schmidt norm, so each expansion coefficient has modulus at most one. The binomial bound for each block, followed by the matrix norm bound for a three-by-four array, gives
$$
 \|(F^{1/2}\otimes I_3)J^*(F^{-1/2}\otimes I_4)\|
 \le D=\sqrt{12}\,(1+2C_\kappa)^{12}.
$$
Inserting $J^*J$ on a vector in $\operatorname{Ran}P$, squaring this estimate and using scalar $v$ yields the actual form inequality
$$
 P L_{\rm static} P\le D^2 J^* L_{\rm phys}^{\oplus4} J
 \quad\hbox{on }\operatorname{Ran}P .
$$
Min–max and compression give for $n=N_t$
$$
 0\le\frac{\operatorname{Tr}[(P L_{\rm static}P)^n]}
               {\operatorname{Tr}T_{\rm phys}^n}
 \le4D^{2n}.                                                            \tag{3}
$$
The denominator is the original signed physical trace. The numerator in (3) specifies the screened projection at *each* time. Its cost is independent of the spatial volume and of $\beta$. The full static trace also includes the spin-three sector and mixing between the two sectors. In particular its compressed spin-three transfer has strictly positive trace at every finite period, since its space is nonempty and $L$ is strictly positive on every nonzero vector. Equations (1)–(3) establish limits of these Wilson-specific screening comparisons; the full signed static-to-physical partition ratio is still undetermined at the negative mass candidate.

## Gauge-dependent intertwiners on a finite set of Fock sites

The obstruction persists for a joint gauge and matter dressing. On a lattice with at least $|S|+1$ sites outside a chosen finite set $S$ containing $x$, let $W(U)$ act only on the Fock factors in $S$ and the external color, and as the identity on the remaining Fock factors. Allow arbitrary measurable dependence on *all* spatial gauge links. Take a gauge-covariant unitary from the local source fiber $\mathcal F_S\otimes V_1$ onto three copies of $\mathcal F_S$. Neither direction of (1) holds for this $W$. For an isometry into finitely many uncharged copies, the upper comparison $W^*T_{\rm phys}^{\oplus q}W\le C T_{\rm static}$ already fails. Here the Fock sites in $S$ are ordered first in the exterior tensor factorization.

The spatial multiplication $A=(vF)^{1/2}$ is continuous and pointwise invertible at finite volume. On either sector the equality of ranges
$$
 \operatorname{Ran} T^{1/2}=\operatorname{Ran}(A K^{1/2})
$$
follows from $T=(A K^{1/2})(A K^{1/2})^*$ by the polar decomposition, including the polar partial isometry on the orthogonal complement of the kernel. Thus the whole range has continuous representatives.

For either fiber choose a vector invariant under simultaneous global color rotations at the identity gauge field, whose coefficient matrix across local and remaining Fock factors has full local rank. For the physical fiber, pair every site in $S$ with a separate outside site and take the invariant maximally entangled vector of each site's Fock representation and its dual. A copy of this dual exists on its outside site since all its spins are real integer-spin representations. For the static fiber, also pair the external adjoint with one further outside site's one-gluino triplet. All unused sites are put in the vacuum. For physical copies the same construction in each copy separately suffices. Write $v_*$ for the chosen vector. The ordinary finite tensor factorization is consistent with the even gauge rotations, independently of the Fock basis ordering.

There exists $\Phi\in\operatorname{Ran} T^{1/2}$ with $\Phi(I)=v_*$. To prove this, the vector $A(I)^{-1}v_*$ is still invariant under all simultaneous global color rotations. Use a fixed spanning tree and parallel transport each site's Fock representation (and the charge if present) from its root to that site in this vector. The result $p(U)$ is an equivariant section under independent local rotations, with $p(I)=A(I)^{-1}v_*$. Each entry is a finite matrix-coefficient polynomial in the spatial links, since every Fock representation is finite dimensional and the paths are finite. Hence $p$ has finite electric Fourier support. All electric eigenvalues on that support are strictly positive, so $p\in\operatorname{Ran}K^{1/2}$ on the same invariant sector. Take $\Phi=A p$.

If $W^*T_{\rm phys}^{\oplus q}W\le C T_{\rm static}$, the range inclusion yields a continuous representative for $W^*\Phi$ for each such physical test section in its own copy. Since $W$ is a local matrix tensored with the remote identity, flatten $\Phi(U)$ into its local-by-remote coefficient matrix. It has full row rank throughout a neighborhood of $I$ by continuity and its prescribed value at $I$. Stacking the test sections for all copies gives full row rank there across their combined local space. This matrix admits a continuous right inverse, obtained by its adjoint times the inverse row Gram matrix. Multiplication of the continuous coefficient matrix of $W^*\Phi$ by that right inverse gives a continuous representative of $W^*(U)$ near $I$. The reverse comparison for a unitary $W$ gives the same conclusion for $W$ by using the full-rank static test section.

At $I$, the local matrix therefore remains an isometry and intertwines the global color rotations. Indeed these identities held almost everywhere and extend to $I$ by continuity and full support of Haar for each fixed constant rotation. The largest spin in $\mathcal F_S$ is $2|S|$, while $\mathcal F_S\otimes V_1$ contains spin $2|S|+1$. No number of copies of the first fiber contains that spin. This contradicts isometry. All test sections, including their remote Fock factors, lie in the actual gauge-invariant static or physical Hilbert spaces. This argument places no pointwise diagonality or commutation condition on the Fock density.
