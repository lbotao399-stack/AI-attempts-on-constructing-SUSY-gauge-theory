# Odd gluino sources on the positive axial Ward root

Take the bare mass $m$ to be any zero in $|m|\le1/R$ of the [three-axis singlet Ward condition](axial_orientation_displacement.md). Use the original normalized Wilson–Majorana integral. Choose $R\to\infty$ in the common window there with $R\le N^{1/16}$, at $g^2=K/\log N$. The three-axis result gives $R^4m\to8/3$. For all large $N$,
$$
 R^{-4}\le m\le 4 R^{-4},\qquad Nm\ge N^{3/4}.
$$
Every fixed-degree gluino correlation with an odd number of gluinos in a region separated by a positive physical distance from its other gluinos tends to zero faster than every inverse power of $N$. Gauge spectators and local coefficients may grow by any fixed power of $N$ in supremum norm. This includes the separated two-point function of local gluino-glue insertions with any polynomially bounded normalization. The explicit spacing sequence is $a=\ell/N$ with fixed positive physical side $\ell$.

**Original denominator.** On every link configuration the Wilson operator is $D_W=m+W+K$ where $K$ is anti-Hermitian and $W$ is the positive covariant Wilson Laplacian. The links are unitary in the adjoint and the antiperiodic temporal sign preserves unitarity. Thus
$$
 \operatorname{Re}(v,D_W v)\ge m\|v\|^2,\qquad \|D_W^{-1}\|\le m^{-1}.
$$
The real oriented Majorana Pfaffian at positive mass is positive by continuous mass deformation from the positive infinite-mass orientation, since the bound holds throughout that deformation. Equivalently any overall basis orientation cancels in the normalized integral. For each configuration a Grassmann expectation is the finite Wick sum with covariance $(CD_W)^{-1}$. The remaining normalized gauge measure is positive, of total mass one.

**Separated contraction.** Let $d(x,y)$ be graph distance on the periodic lattice including the temporal seam. Conjugate $D_W$ by multiplication by $e^{\alpha d(x,y)}$ as a function of $x$ for fixed $y$. Each of the eight nearest-neighbor hopping terms has operator norm at most one (the spin factor is an orthogonal projector); its difference from the unconjugated term has norm at most $e^\alpha-1$. Choose $\alpha=\log(1+m/16)$. The total difference has norm at most $m/2$. The resolvent identity or the norm-convergent Neumann series gives
$$
 \|(CD_W)^{-1}(x,y)\|\le 2m^{-1}e^{-d(x,y)\log(1+m/16)} .
$$
The charge matrix is a fixed unitary on spin indices in the repository normalization. At $0<m\le1$, $\log(1+m/16)\ge m/17$.

For $2k$ gluino rows, every pairing has an edge leaving the odd region. If the separation of the supports is at least $\delta>0$ in physical lattice distance, that edge spans at least $N\delta/\ell$ links. All remaining inverse blocks obey $m^{-1}$. For unit rows, the absolute conditional moment is therefore bounded by
$$
 2(2k-1)!!\,m^{-k}\exp[-\delta Nm/(17\ell)] .
$$
The same estimate holds after the actual normalized gauge integral. Gauge transports are unitary, and local gauge tensors, finite spin-color sums, spatial smearings and plaquette renormalizations with total coefficient norm $O(N^s)$ multiply it by at most $C N^s$. On the chosen root the resulting bound is $2C(2k-1)!!N^{s+k/4}e^{-\delta N^{3/4}/(17\ell)}$. Thus this particular zero of a gauge-invariant axial estimator can coexist with physical suppression of the odd-gluino sector. Its separation dependence is essential in assessing the soft-mass criterion B08.
