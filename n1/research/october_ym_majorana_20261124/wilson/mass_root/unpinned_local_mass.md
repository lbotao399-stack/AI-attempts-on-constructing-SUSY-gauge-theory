# A short-path two-gluino mass zero in the original unpinned signed ensemble

Fix a finite Wilson thermal torus with every fine period at least three, $V$ fine sites, and $|m|\le1/2592$. All original fields, temporal gauge holonomies and Pfaffian signs are integrated. Use the original local covariant central differences, Wilson real part $H$, skew Dirac part $A$ and scalar operator $B$ of [the local calculation](local_point_source_mass.md), so $D_W(m)=m+H+A$. Write $P_{2,m}$ for the complete unnormalized two-field Berezin coefficient, equal to $P_mD_W(m)^{-1}$ at invertible configurations, with $P_m=\operatorname{Pf}(CD_W(m))/\operatorname{Pf}C$. Define for the two physical-insertion kernels $J=A$ and $J=B-HA$
$$
 I(J)=\int e^{-S_W/g^2}\operatorname{Re}\operatorname{Tr}(JP_{2,m})\,dU,
 \qquad M_g(m)=\frac{I(B-HA)}{I(A)}.                          \tag{1}
$$
Both are translation-invariant sums of gauge-invariant bilinears whose actual paths have at most two fine hops. There is no point mass insertion and no holonomy cut. The common physical vacuum denominator cancels in (1). On this fixed torus, for sufficiently large $\beta=4/g^2$, (1) has exactly one zero on the whole stated mass interval. It is simple and real analytic in $\beta$.

## The unmodified polynomial and its exceptional flats

The original Berezin contact identity, first off the singular locus and then polynomially, gives
$$
 I(B-HA)-m I(A)= I(B+A^2),\qquad
 B+A^2=\sum_{\mu<\nu\ {\rm axis\ pairs}}\gamma_\mu\gamma_\nu
                                   [\nabla_\mu,\nabla_\nu] .
 \tag{2}
$$
Indeed $B-(H+m)A=B+A^2-D_W(m)A$ and $\operatorname{Tr}A=0$. As before $\|B+A^2\|\le6\sqrt{2S_W}$. All coefficients of $P_{2,m}$ and their first mass derivatives are uniformly bounded on this fixed compact torus and mass interval, including their singular strata.

At a flat field the commuting unitary adjoint shifts, with the thermal sign, have joint phases $k_\mu$. When the Pfaffian is nonzero the denominator integrand is
$$
 P_m\operatorname{Re}\operatorname{Tr}[A D_W(m)^{-1}]
  =4P_m\sum_{k\ {\rm joint\ spinless\ modes}}
   \frac{\sum_\mu\sin^2k_\mu}
        {(m+\sum_\mu(1-\cos k_\mu))^2+\sum_\mu\sin^2k_\mu}.
 \tag{3}
$$
The neutral Cartan color always supplies a nonzero term at temporal momentum $\pi/N_t$. A flat zero is possible in the stated interval only at $m=0$ with all four phases zero. The neutral color cannot cancel the temporal spin sign. A charged zero requires temporal adjoint eigenvalue $-1$ and spatial adjoint eigenvalue $+1$ in each direction. Fundamental flat holonomies commute. This requires zero trace of the temporal fundamental holonomy and each spatial fundamental holonomy to be central. Conversely precisely those flats have eight zero coordinates, the two transverse colors times four spins. At those flats $P_m$ has the factor $m^4$ and retains its positive-mass sign on either side. Every other flat has positive $P_m$ throughout the interval by continuation from positive mass. At an exceptional flat and $m=0$ every two-field minor vanishes, as at least eight coordinates must be saturated. Thus (3), interpreted through its polynomial, is nonnegative on all flats and strictly positive except for the described exceptional configurations and mass.

## A uniform fraction of the fixed-torus gauge law on ordinary flats

Use a single global rooted spanning tree only in the proof of the scalar integral estimates. It removes $V-1$ links with independent normalized Haar frame variables; the integrands are invariant. The dimension remaining is $D_0=3(3V+1)$. At a flat field with noncentral temporal holonomy the tree-fixed flat locus is a smooth six-dimensional manifold. Its four commuting based holonomies determine every tree-fixed edge by following its based loop in the torus fundamental group. Locally the noncentral temporal matrix provides a smooth common oriented axis with two parameters. The four Cartan holonomies then have four angular parameters. These parameterizations agree with smooth words in the actual based holonomies, including when a spatial holonomy happens to be central. This supplies both a local embedding and its inverse on the flat set.

The Wilson Hessian is a positive constant times the square of the linearized plaquette curl. Its kernel has precisely these same six dimensions on the tree section. For a direct check choose a gauge with constant commuting link roots of the holonomies and Fourier diagonalize the adjoint periodic shifts **without a thermal minus sign** in this gauge calculation. At a joint eigenmode the differential maps a four-link vector $v$ to $q_\mu v_\nu-q_\nu v_\mu$, with $q_\mu$ the covariant shift eigenvalue minus one. Its kernel has dimension one when $q\ne0$ and four when $q=0$. Only the neutral constant color has $q=0$, since a noncentral temporal fundamental holonomy acts nontrivially on both transverse adjoint characters. Of the $3V$ complex spinless color momenta, $3V-1$ therefore contribute one each, leaving complex kernel dimension $3V+3$, equal to the real dimension before complexification. The $3(V-1)$ rooted infinitesimal vertex directions span a subspace of this kernel complementary to the spanning-tree section. The tree-fixed kernel dimension is $6$.

All exceptional flats form a compact subset of this regular manifold. In finitely many ordinary smooth coordinate neighborhoods around that subset use a local tangential variable and $D_0-6$ normal variables $y$. The pure Wilson action vanishes along $y=0$ with zero derivative. Its positive normal Hessian and Taylor's formula on smaller neighborhoods bound it above and below by fixed positive multiples of $|y|^2$. The Haar Jacobian there is smooth and bounded above and below. Choose an open neighborhood $U$ of all exceptional flats lying in finitely many such patches, with closure disjoint from a chosen safe regular flat, for instance one with temporal eigenangle $\pi/4$. Integration over the normal variables bounds its pure-gauge mass by $C_Vg^{D_0-6}$. In a smaller patch about the safe regular flat disjoint from $U$, integrate a fixed open set in the tangential variables and a normal ball of radius $g$. This gives mass at least $c_Vg^{D_0-6}$. Consequently the normalized pure Wilson gauge law places at least $c_V/(C_V+c_V)>0$ outside $U$, regardless of possible further contributions from singular central flats.

The compact set of flat fields outside $U$ has the denominator integrand in (3) bounded below by a fixed $d_V>0$, uniformly in $m$. Compactness and continuity preserve half this bound on sufficiently low-action fields outside $U$. On all sufficiently low-action fields the same integrand is at least $-\epsilon$ for any prescribed $\epsilon>0$, uniformly in $m$, since it is nonnegative on every flat. The probability of the remaining fixed positive-action exterior tends to zero exponentially, after dividing by the pure-gauge partition lower bound $c_Vg^{12V}$. Take $\epsilon$ smaller than one eighth of $d_V c_V/(C_V+c_V)$. This proves the positive uniform denominator bound in the actual unpinned integrals
$$
 \inf_{|m|\le1/2592}\frac{I(A)}{\int e^{-S_W/g^2}dU}>d'_V>0
$$
for sufficiently small $g$. The auxiliary pure-gauge normalization cancels between the numerator and denominator in (1). This argument allows (3) to have either sign on individual nonflat gauge fields.

## The fixed-volume root

The pure-gauge mean of $\sqrt{S_W}$ is at most $C_Vg(1+\sqrt{\log(1/g)})$ by the product-ball and compact-tail estimate in the linked calculation. Apply this to (2) and its mass derivative, using the polynomial bounds on the complete two-field minors, the lower bound just proved and the bounded first derivative of the denominator after common normalization. Then
$$
 \sup_{|m|\le1/2592}
 \left(|M_g(m)-m|+|\partial_m M_g(m)-1|\right)
 \le C_Vg(1+\sqrt{\log(1/g)}).
$$
For small $g$ the endpoint signs are opposite, $\partial_m M_g\ge1/2$, and the unique simple zero obeys the same bound on its absolute value. Real analyticity follows from finite compact integrals analytic in $\beta$ and polynomial in the mass before division. The actual signed physical partition is positive on this entire interval by the thermal transfer theorem. The original two-field and differentiated four-field coefficients keep their full moments and contacts under normalized blocking. The fixed-volume condition is an operational short-path mass probe. Its thresholds and the identification of its zero with the physical Ward mass on a refining sequence remain open.

## Quadratic displacement at fixed physical torus in lattice units

The [four-toron estimate](thermal_center_limit.md) gives $Z_{\rm gauge}(\sqrt{2}g)/Z_{\rm gauge}(g)\le C_V$ at small $g$, by taking the ratio of its upper and lower bounds. Here each partition is labeled by its gauge coupling. Since $x^q e^{-x}\le C_q e^{-x/2}$ on $[0,\infty)$, the true normalized pure-gauge expectation obeys $\mathbb E_{\rm gauge} S_W^q\le C_{V,q}g^{2q}$ for every fixed $q>0$.

The spin trace of (2) has a stronger pointwise bound. Put $D=D_W(m)$ and write
$$
 \frac{\operatorname{Pf}[C(zI+D)]}{\operatorname{Pf}C}
     =z^{6V}+a_1 z^{6V-1}+\cdots+a_{6V},\qquad a_0=1 .
$$
The product of this polynomial and $(zI+D)^{-1}$ is itself a polynomial in $z$, by the original two-field complementary-minor identity. Multiply its expansion at infinity by the convergent geometric series for $(zI+D)^{-1}$ and read the constant term. One obtains on all backgrounds
$$
 P_{2,m}=\sum_{l=0}^{6V-1} a_{6V-1-l}(-D)^l .
$$
Every scalar coefficient and its first $m$-derivative is bounded uniformly at this fixed volume. Expand each matrix power in the finite covariant shifts and their inverses. Reorder each resulting word by adjacent interchanges of distinct axes (same-axis inverse pairs cancel exactly). Each interchange changes the matrix by at most $2\max_p|U_p-I|\le\sqrt{2S_W}$, with the unitary preceding and following factors. Its spin coefficient is fixed, and there are finitely many words depending only on $V$. If these shifts commuted, the Clifford square of $A$ would be $\sum_\mu\nabla_\mu^2$ and $H$ would commute with it, so every reordered polynomial in $D$ would have only spin-scalar and spin-vector components. Equivalently, first reduce each Laurent monomial to canonical ordered form, then collect its full spin matrix: cancellation of the higher Clifford grades takes place at each monomial in the commuting Laurent algebra. It follows that the distance of $P_{2,m}$ from this scalar-plus-vector spin subspace is bounded by $C_V\sqrt{S_W}$, also after its first mass derivative. No color or spatial commutativity of the actual operators is assumed in this estimate.

The spin trace of each $\gamma_\mu\gamma_\nu$ with $\mu<\nu$ against a spin scalar or spin vector is zero. The curvature matrix in (2) already costs $6\sqrt{2S_W}$. Consequently, including every singular history,
$$
 |\operatorname{Tr}[(B+A^2)P_{2,m}]|
 +|\partial_m\operatorname{Tr}[(B+A^2)P_{2,m}]|\le C_V S_W .
$$
Use the positive denominator bound and the first pure-gauge energy moment to obtain
$$
 \sup_{|m|\le1/2592}
 (|M_g(m)-m|+|\partial_mM_g(m)-1|)\le C_Vg^2 .
$$
In particular the unique physical unpinned short-path zero has magnitude at most $C_Vg^2$. The coefficient and the torus dependence of this bound are not determined by the one-loop Ward coefficient.
