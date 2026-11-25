# A quantitative upper bound on the Wilson ground parity splitting

On the [original spatial Wilson transfer](ground_state_wilson_parity.md) take $M=N^3$, $\beta=4\log N/K$, $K>0$, and $|m|\le1/2592$. For all sufficiently large $N$ and $|m|$ sufficiently small,
$$
          |\log(\Lambda_+/\Lambda_-)|\le C(|m|+\beta^{-1/7}).
\tag{1}
$$
Here $\Lambda_+,\Lambda_-$ are the respective largest physical even and odd transfer eigenvalues. This bound uses a definite profile side and electric cutoff at each $N$.

**A variational vector on the two sides of the transfer.** Write the original transfer in the slice representation as $T=A K_\beta A$, with $A=(vF)^{1/2}$ the positive gauge and Fock multiplier, and $K_\beta$ the positive electric convolution. Set $V=K_\beta^{1/2}A/\|T\|^{1/2}$. This is a contraction; $V^*V$ is the normalized slice transfer and $VV^*$ the normalized electric transfer. Let $P$ be the slice projector onto its top eigenspace, $r=\operatorname{Tr}P$, and put $\Psi=P/\sqrt r$, $\Phi=V\Psi$. These are Hilbert–Schmidt operators of norm one and their induced left states are the normalized ground projectors in the two representations. The rectangular [spatial and electric estimates](physical_running_pressure.md) pass to the full ground projectors by taking time extent to infinity first. Thus each spatial elementary loop has mean squared chord at most $C/\beta$ in the slice ground state and the electric dimension $d=2j+1$ on each bond satisfies
$$
   \mathbb E_0\min(1,d^2/\beta^2)\le C/\beta ,
\tag{2}
$$
since the left integrand is bounded by a constant times $\sqrt{1+(d/(2\beta))^2}-1$ on $d\ge0$. These two estimates hold uniformly in the displayed mass range.

Let $B$ be the [odd Dirichlet-profile Clifford unitary](thermal_parity_low_energy.md) using a cube of side $R$, $2\le R<N/3$, one fixed spin component and three distinct adjoint colors. Use for each site's path to the corner root the coordinate-order tree. Set $B'=F^{-1/2}BF^{1/2}$ acting in the slice representation. Exactly
$$
                 V B'\Psi= K_\beta^{1/2}B K_\beta^{-1/2}\Phi .
\tag{3}
$$
Indeed $v$ is scalar and commutes with $B$, and $K_\beta^{-1/2}\Phi=A\Psi/\|T\|^{1/2}$ is in the Hilbert space at each finite volume.

**The Fock change.** For one canonical coefficient row of $B$, conjugation by $F^{-1/2}$ acts by the bounded one-particle matrix $S^{-1/2}$ of the [canonical slice computation](signed_slice_gluino_hierarchy.md). On its fixed common positive spectral interval, $|s^{-1/2}-1|\le C|s-1|$. The matrix $S$ factors into the two bounded pair shears and the occupation blocks $B_m^{\pm1}$ or their transposes. For the tree-transported Dirichlet row, the row norms of each shear minus the identity, and of each occupation block minus the identity, are bounded by a fixed constant times $|m|$ plus the sum of its six covariant spatial first-difference norms. Indeed the pair shear's symbol is the finite sum of differences of the forward and backward shifts; $B_m-I$ is the scalar $m$ plus the spatial Wilson differences, and $B_m^{-1}-I=-B_m^{-1}(B_m-I)$. Real adjoint links give the same bounds for the dual rows. Expanding the product minus the identity into these three differences, preceded only by bounded factors, proves the same bound for $S-I$ on each input row.

In the tree frame each interior bond has a curvature filling of at most $CR$ elementary faces: a single coordinate step commutes past the remaining segments of the coordinate-order path. The mean squared chord of its adjoint holonomy is at most $CR^2/\beta$ by telescoping, Cauchy–Schwarz and the single-face bound. The ordinary squared gradient of the normalized profile is $12\sin^2[\pi/(2(R+1))]$. In the covariant row difference multiply the bond chord by the scalar endpoint amplitude; the squared amplitudes sum to one. At the cube boundary use the zero extension, so an edge with zero row at one endpoint requires no holonomy bound. The elementary $L^2$ triangle inequality now gives a ground root-mean-square row error at most $C(|m|+R^{-1}+R/\sqrt\beta)$. All three transformed rows are uniformly bounded in canonical norm at each spatial link configuration. Telescoping their product and applying the canonical row operator bound after the fiberwise comparison proves
$$
             \|(B'-B)\Psi\|_{\rm HS}
             \le C(|m|+R^{-1}+R/\sqrt\beta).
\tag{4}
$$

**The electric change.** In the joint spin sectors of the cube define the nonnegative diagonal operator $J$ by $J^2=\sum_{e\;\mathrm{cube\ bonds}}\min(1,d_e^2/\beta^2)$, where $d_e$ is the dimension on bond $e$. Let $\Pi_a$ project onto $J\le a$ for $0<a<1/3$. These projections preserve Gauss invariance and parity, and (2) gives $\mathbb E_0 J^2\le CR^3/\beta$. Every monomial of $B$ comprises three simple root paths of total length at most $9R$. Clebsch–Gordan shifts on a single adjoint link change the dimension by at most two, and each path visits a given link at most once. Every nonzero spin block of the entire unitary therefore shifts at most $9R$ bond labels with individual dimension changes at most six. The Euclidean norm inequality on the vector of the clipped dimensions $\min(1,d_e/\beta)$ implies $|J_{\rm out}-J_{\rm in}|\le C\sqrt R/\beta$. Take $C\sqrt R/\beta<a/2$. Then $(I-\Pi_a)B\Pi_{a/2}=0$. Unitarity, the probability bound from (2), and $\sqrt{1-p}\ge1-p$ on the squared Hilbert–Schmidt norm yield
$$
                 \|\Pi_a B\Phi\|_{\rm HS}
                       \ge 1-C R^3/(\beta a^2) .
\tag{5}
$$

Replace each cube bond log electric eigenvalue $\log\lambda_d(\beta)$ by its value at $\min(d,\lceil\beta\rceil)$. Let $H$ be half the sum of these capped logarithms over the cube bonds. The relevant bounded multiplier is $\Pi_a B\Pi_{2a}$. In every nonzero joint block both endpoints have $J\le2a<1$, so all participating dimensions are below $\beta$ and their squared normalized sum is at most $4a^2$ at either end. The adjacent Bessel bounds in the [electric pressure proof](physical_running_pressure.md) give $|\log\lambda_{d'}-\log\lambda_d|\le C |d'-d|(1+d+|d'-d|)/\beta$ for these dimensions. On the at most $9R$ changed bonds, Cauchy–Schwarz bounds the sum of their $d/\beta$ by $C\sqrt R\,a$. Thus between eigenspaces of $H$ at $h,h'$ the block of $\Pi_a B\Pi_{2a}$ vanishes whenever $|h'-h|>\epsilon=C(\sqrt R\,a+R/\beta)$. The finite number of possible $H$ eigenvalues may grow with the cube size.

Choose a fixed smooth real function $\chi$ equal to one on $[-1,1]$ and zero outside $[-2,2]$. For $0<\epsilon\le1$, the Fourier transform of $m_\epsilon(t)=(e^t-1)\chi(t/\epsilon)$ has $L^1$ norm at most $C\epsilon$. Indeed after rescaling $t=\epsilon u$, both the function $(e^{\epsilon u}-1)\chi(u)$ and its first two derivatives on $[-2,2]$ are bounded by $C\epsilon$. Integrate twice by parts in its Fourier integral on large frequencies and use the $L^1$ bound on the function at bounded frequencies. The Fourier $L^1$ norm is invariant under the argument rescaling. On each nonzero block of $\Pi_aB\Pi_{2a}$ the difference $e^{h'-h}-1$ agrees with $m_\epsilon(h'-h)$. Fourier inversion on this finite spectral decomposition represents $e^H\Pi_aB\Pi_{2a} e^{-H}-\Pi_aB\Pi_{2a}$ as the integral of unitary conjugates of $\Pi_aB\Pi_{2a}$ against that Fourier transform with its inverse-transform normalization. The projected multiplier has norm at most one, so the norm of the difference is at most $C\epsilon$.

After projection of the output onto $\Pi_a$, only inputs with $J\le2a$ can contribute. On these blocks the original and capped logarithms agree, and the original unmarked electric factors commute through $B$. Hence for $\epsilon\le1$,
$$
 \|\Pi_a(K_\beta^{1/2}B K_\beta^{-1/2}-B)\|
             \le C(\sqrt R\,a+R/\beta).
\tag{6}
$$
The identity holds first on finite Peter–Weyl sums and gives a bounded projected extension; truncating the vector $K_\beta^{-1/2}\Phi$ identifies it on the state of (3).

**The scale.** Combine (3)–(6), the contraction property of $V$, and the triangle inequality. If the full top eigenspace already meets both parities the splitting is zero. Otherwise it has a single parity, and the largest singular value of $V$ on the opposite sector is $\sqrt{\min(\Lambda_+,\Lambda_-)/\max(\Lambda_+,\Lambda_-)}$. It bounds $\|V B\Psi\|_{\rm HS}$ from above, since $B$ is odd and unitary. On the other hand
$$
 \|V B\Psi\|_{\rm HS}\ge
 1-C\big[|m|+R^{-1}+R/\sqrt\beta+
              R^3/(\beta a^2)+\sqrt R\,a+R/\beta\big].
$$
Take $R=\lfloor\beta^{1/7}\rfloor$ and $a=R^{-3/2}$. The last three terms are $O(\beta^{-1/7})$, and $C\sqrt R/\beta<a/2$ eventually. Taking the logarithm for sufficiently large $\beta$ and small $|m|$ proves (1). In particular the zero-bare-mass ground parity splitting lies between $c/\beta$ and $C\beta^{-1/7}$ on this trajectory.

**A quantitative thermal window on the same spatial cube.** Take any time period $n\ge\max(3,\log\beta)$, put $Z=\operatorname{Tr}T^n$ and use the same unitary $B$ with these explicit $R,a$. Write $\delta=|m|+\beta^{-1/7}$. The original even and odd probabilities $p_+,p_-$ in the ordinary thermal trace satisfy
$$
           -\log\min(p_+,p_-)\le C(1+n\delta).
\tag{7}
$$
For $n^{-1}\le\omega\le1$ the thermal spectral weight of $B$ outside the two-sided fine-energy window $|\log(\lambda_i/\lambda_j)|<\omega$ is at most $C\delta/\omega$. In particular the explicit box of side $\lfloor\beta^{1/7}\rfloor$ has weight tending to one in the prescribed window of width $\sqrt\delta$ at cubic period $n=N$ whenever $m\to0$.

Indeed write $X=T^{(n-1)/2}/\sqrt Z$ and $Y=K_\beta^{1/2}A X$. Now $Y$ has Hilbert–Schmidt norm one and its left state is the exact electric thermal density by polar equivalence of the transfers. In the slice representation define the nonnegative reflected square $C_E(t)=\operatorname{Tr}(T^{n-t}E^*T^t E)/Z$ for any bounded physical multiplier $E$. The squared norm of $K_\beta^{1/2}A E X$ is $C_E(1)$. For $E=B'-B$, both $C_E(0)$ and $C_E(n)$ are at most $C(|m|+R^{-1}+R/\sqrt\beta)^2$: the proof of (4) bounds the **fiberwise operator norm** by the same row errors before integrating, and the rectangular spatial estimate has bounded factor $1+(n^{-1}+(nM)^{-1})\log\beta$ in this range. The positive transfer spectral series is logarithmically convex in $t$, giving that upper bound on $C_E(1)$ too. Applying (3) with these new boundary factors, the electric estimate (2) in its original rectangular version, and (5)–(6) gives $C_B(1)^{1/2}\ge1-C\delta$. Both endpoint squares for $B$ itself equal one by unitarity. Convexity of $\log C_B(t)$, applied to its secant from zero to one, gives $C_B(n/2)\ge C_B(1)^{n/2}$. Since $B$ is odd, sectorwise Hilbert–Schmidt Cauchy–Schwarz gives $C_B(n/2)\le2\sqrt{p_+p_-}$. This proves (7) even when $n\delta$ is small.

In a parity and transfer eigenbasis put mass $\lambda_i^n |B_{ji}|^2/Z$ at $E=\log(\lambda_i/\lambda_j)$. This probability measure is denoted here by $\mu$. Since $B^*=-B$, reflection from a positive $E$ to $-E$ multiplies the mass by $e^{-nE}$. Therefore
$$
      1-C_B(1)=\int_{E>0}(1-e^{-E})(1-e^{-(n-1)E})\,d\mu(E)
                \le C\delta .
$$
For $E\ge\omega\ge1/n$ and $n\ge3$ the second factor is bounded below by a fixed positive constant, and for $\omega\le1$ the first is at least $(1-e^{-1})\omega$. The negative tail is at most the positive tail by detailed balance. This proves the stated outside probability. On the [negative exclusion interval](joint_spatial_plaquette_caps.md) the resulting two bounds at cubic thermal period give $c_b N/\beta\le-\log p_-\le C N\beta^{-1/7}$ for all large cutoffs.
