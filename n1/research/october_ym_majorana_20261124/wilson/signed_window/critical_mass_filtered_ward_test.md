# Testing the original zero-momentum Ward denominators at critical stiffness scale

Use the original [three reflected zero-momentum Ward sources](critical_mass_zero_momentum_ward_lower.md), $g^2=K/\log N$, and any prescribed real $m=m_N\to0$. For every original empty gap, with $d$ the fixed padded duration,

$$
 \sup_{0\le t\le N-2d}\max_{j\;\mathrm{Gram\ eigenvalues}}
  |\log\lambda_j(G_N(t;m))|\le C_{K,d}N^4(|m|+g^2).                \tag{1}
$$

This holds for every $m=-b g^2$ without shifting the mass, and for the two zero-momentum positive parity norms of the full unsplit mass source. The added spatial differences occur only in test columns in the proof. The matrix bounded in (1) has the original unfiltered clovers, gluinos, backward differences and point-split currents.

**A transported inverse for a filtered row.** Let $q(k)=[\sum_{j\;\mathrm{spatial\ axes}}(1-\cos k_j)]^2$ on the spatial Brillouin torus. In each original test row at its single gluino collect its clover, split transports and spin matrices into the rooted coefficient $F_y$ at site $y$. Replace the gluino there by the linear combination of gluinos at the finitely many spatial offsets of $q$, transported back along coordinate-ordered spatial paths, with coefficients the spatial Fourier coefficients of $q$. The output after putting the color transport on the coefficient instead gives a row $v_q$ supported on that same time sheet, with factors $N^{-3/2}F_y$. These trial sources are gauge invariant. Time reflection acts on their real spatial paths and leaves their filter intact.

On the infinite flat massless lattice multiply the original free Dirac inverse symbol by $q(k)$, and write $H(z)$ for the resulting spin kernel at four-dimensional displacement $z$. It solves $D_0 H=q\,\delta_{t=0}$. Near four-momentum zero this multiplier and its derivatives of order $j$ have norm at most $C_j |p|^{3-j}$, since the Wilson inverse has order $-1$ and $q$ vanishes to fourth order. On a dyadic annulus of radius $w$ its Fourier coefficient is bounded by $C w^7\min(1,(w|z|)^{-8})$ after eight integrations by parts in a largest coordinate. The smooth complement has faster decay. Thus $\|H(z)\|\le C(1+|z|)^{-7}$ and

$$
            \sum_{z\;\mathrm{lattice\ displacements}}
             (1+|z|)\|H(z)\|<\infty .                              \tag{2}
$$

This also applies to any fixed finite spatial filter vanishing to fourth order and to the adjoint Dirac operator with the conjugate spin factors.

For each $y$ and displacement $z$ transport $F_y$ to $y+z$ along the coordinate-ordered path in the covering lattice. Include its actual thermal spin sign when it winds. Multiply by $H(z)$ and $N^{-3/2}$ and add all its contributions at their torus endpoints; call the resulting fine field $\Phi$. For a positive gauge probability with uniform fourth-moment norms $\|1-U_P\|_{L^4}\le Cg$ and $\|F_y\|_{L^4}\le C$, let $D$ be the actual Wilson matrix with the same hopping and a diagonal mass of magnitude at most $M_0$. Writing $w_t$ for a field on the time sheet $t$, one has

$$
 \sum_{t\;\mathrm{time\ sheets}}(\mathbb E\|\Phi_t\|^2)^{1/2}\le C,
 \qquad
 \sum_{t\;\mathrm{time\ sheets}}
       (\mathbb E\|(D\Phi-v_q)_t\|^2)^{1/2}\le C(g+M_0).            \tag{3}
$$

To check the residual, the extra true hop on the ordered path to $y+z$ differs from the ordered path to its new endpoint by a product of at most $C(1+|z|)$ conjugated elementary plaquettes. Commute this last step past the later coordinate segments in the covering paths. Their thermal signs agree. Multiplying each chord by $F_y$ costs $C g$ in probability $L^2$ by fourth-moment Hölder. Replacing the hop paths by the ordered paths leaves exactly the transported filter $v_q$ by the free inhomogeneous equation. On each sheet a fixed displacement gives a spatial translation, and its $N^{-3/2}$ factor cancels the square root of the spatial volume in the row norm. Now apply the triangle inequality in $L^2$ of the spatial row and sum first over output times and then (2). The diagonal mass contributes $C M_0$. The same proof without the hop error gives the first inequality. This construction allows paths that wind, with the absolutely summable bound (2) uniform on every original torus.

**Auxiliary comparison at $\mu$ of order $|m|+g^2$.** Put the given mass on both marked intervals and $\mu=C_0(|m|+g^2)$ everywhere else. Take $C_0$ a sufficiently large fixed constant below in the sense that it is chosen before $N\to\infty$. The [temporal inequality](critical_mass_zero_momentum_ward_rate.md) gives $\operatorname{Re}D\ge c_b(W_0+W_s+\mu I)$ by retaining half of both original Wilson half-Laplacians. The constants $c_b>0$ can be fixed for every sufficiently large $C_0$. A unit single-site row has a bounded diagonal quadratic form against $(\operatorname{Re}D)^{-1}$ uniformly in $N,\mu$ by the scalar four-dimensional heat comparison, since $N^4\mu\to\infty$. Thus every site-to-site inverse block is bounded deterministically by factoring through $(\operatorname{Re}D)^{-1/2}$, and each fixed-link log-Pfaffian derivative is $O_b(1)$. The gap $c_b\mu$ suffices for the pointwise spin-seam comparison $C N^4\mu^{-2}e^{-cN\mu^2}\to0$. Every plane still contains an original spatial axis for the positive thermal transfer. Its one-face exponential moment, the fixed-link Haar equation and its skew-transfer test give all the uniform moments of (3) and convergence to the centered lattice Maxwell law at fixed offsets, as in the [layered test](critical_mass_full_reflected_ward_rank.md). The moment bounds in (3) are independent of the sufficiently large fixed $C_0$.

For one-time rows $a,b'$ the scalar temporal heat bound of the [shrinking-gap estimate](critical_mass_zero_momentum_ward_rate.md) on both ends of the accretive factorization yields, at arbitrary time separation,

$$
              |a^*D^{-1} b'|\le C_b\mu^{-1/2}\|a\|\|b'\| .         \tag{4}
$$

For any original bra $u$ a finite sum of sheets with bounded expected row squares, (3)–(4) give

$$
 |\mathbb E[u^*D^{-1}v_q-u^*\Phi]|
       \le C_b (g+\mu)/\sqrt\mu
       \le C_b(C_0^{-1/2}+\sqrt\mu).                               \tag{5}
$$

Its charge matrix, finite spins and finite clover terms are constant factors. The same upper estimate applies with a filtered test bra. For the first term $\mathbb E[u^*\Phi]$, each fixed displacement in (2) is a local, rooted, two-clover moment times the specified free inverse coefficient. The original roots for the clovers are joined by precisely the path in $\Phi$, up to the finitely many existing split offsets. The spatial sum cancels the two normalizing factors by translation invariance. Each limiting moment is the Maxwell moment. The omitted large displacements have uniformly small total absolute cost by (2) and clover Cauchy–Schwarz. Thus this term converges to the free zero-momentum pairing of the original first source with the second having multiplier $q(k)$ on its gluino momentum. The same proof gives a uniformly bounded norm matrix for two filtered sources.

At the fixed disjoint test gap the mixed free matrix is strictly positive: the free positive measure of the [two-shell calculation](reflected_physical_ward_gram.md) has been multiplied by $q(k)>0$ on both nonzero momentum patches with photon momentum $-k$. The same applies to the two temporal parity tests by their free spin projections. Take $C_0$ so large in (5) that the finite mixed matrix has smallest singular value bounded below by a positive constant eventually; choose it after fixing this free matrix. For every unit coefficient vector the original auxiliary reflected Gram consequently has a fixed positive lower by Hilbert–Schmidt Cauchy–Schwarz against the filtered columns, whose reflected norm matrix is bounded above. Both families use the very same marked intervals and outside transfers; the positive Gram block representation thus holds for their mixed entries. The [one-step transfer comparison, (2)–(6)](critical_mass_zero_momentum_ward_lower.md) gives log cost $C_d[N^4|m-\mu|+N^3+N\log N]$ at **all original gaps** for the original unfiltered rows. This proves (1). The fixed auxiliary threshold may be taken simultaneously for the finite list of spin and source matrices.
