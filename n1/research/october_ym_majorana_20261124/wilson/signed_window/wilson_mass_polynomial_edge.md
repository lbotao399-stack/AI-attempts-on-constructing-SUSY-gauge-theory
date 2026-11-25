# The complete Wilson Pfaffian has few complex mass zeros near the physical branch

At each fixed gauge configuration let $P(m)$ be the original antiperiodic adjoint Majorana Pfaffian, with the full polynomial dependence on the *complex scalar bare mass* $m$. On a four-torus of side $N$, $V=N^4$, for $0<d\le1$, uniformly on every gauge history,

$$
 \#\{P(m)=0:\ \operatorname{Re}m\ge-d\}\le C(1+Vd^2),\qquad
 \sum_{\substack{m:\ P(m)=0\\\mathrm{algebraic\ multiplicities}}}
       (d+\operatorname{Re}m)_+\le C(d+Vd^3).
$$

Here $u_+=\max(u,0)$ and every root is counted with its full algebraic multiplicity, without a diagonalizability assumption. In particular the total number of actual orientation changes as the mass traverses the entire interval $[-M/\beta,0]$ is at most $C_M(1+V/\beta^2)$ for every field, irrespective of the gauge stiffness or its normalization. This is a bound on all masses in the interval at once. The sum on the right measures their total depth inside a strip, also for nonreal roots.

**Schur triangularization.** The roots of $\det(D_0+mI)$ are minus the eigenvalues of the unshifted nonnormal Wilson matrix $D_0$. Since this determinant is $P(m)^2$ times a nonzero mass-independent charge factor, its root multiplicities are twice those of $P$. Choose an orthonormal Schur basis $u_j$ making $D_0$ upper triangular, with diagonal eigenvalues $z_j$. Its Hermitian part is the full positive covariant half-Laplacian $W$. Thus $\operatorname{Re}z_j=(u_j,Wu_j)\ge0$. For every $t>0$, scalar spectral Jensen in each basis vector gives

$$
 \sum_{j\;\mathrm{Schur\ slots}}e^{-t\operatorname{Re}z_j}
                 \le\operatorname{Tr}e^{-tW}.
$$

The latter diagonal trace is bounded by twelve times the free periodic scalar heat trace. Each returning nearest-neighbor path has unitary color transport and a real seam sign; taking norms and summing gives scalar domination. In each axis $\sum_{k=0}^{N-1}\exp[-t(1-\cos(2\pi k/N))]\le C(1+N/\sqrt t)$ for $t\ge1$ by the quadratic bound on centered momenta. The product gives $C(1+V/t^2)$, also valid on rectangular tori in the form $C\prod_i(1+N_i/\sqrt t)$. Taking $t=1/d$ proves the first bound. Tonelli over $0<u<d$ then gives the second. All these roots also obey $|m|^2\le -8\operatorname{Re}m$ since $D_0$ is four times the identity minus a sum of four unitary spin-projected shifts, so $|z_j-4|\le4$. A root exactly on the imaginary axis is therefore at zero.

**Relation to the retained source polynomial.** In the [box spectral reduction](critical_mass_local_spectral_reduction.md) choose the fixed box spectral cutoff $3d$, independent of the subsequent complex mass. The compression on the discarded slots has Hermitian part at least $(3d+\operatorname{Re}m)I$. Its determinant is zero-free on the whole open half-plane $\operatorname{Re}m>-3d$. Accordingly the Pfaffian Gaussian elimination, continued holomorphically in $m$ there, puts every zero in the displayed closed half-strip into the same retained polynomial/rational Schur factor, preserving its exact order. Away from zeros the high Pfaffian stays positively oriented on the real interval by the original Majorana convention. Only real zeros of odd Pfaffian multiplicity can reverse the sign, so the first bound applies to all such reversals without a transversality hypothesis. This does not control the separation between individual real roots, their signed Haar cancellations, or the physical Ward-selected mass.

**The Maxwell coefficient for the complex mass roots.** On the physical refinement $\beta=4\log N/K$, $K>0$, fix $0<b_1<b_2<12G_4(0)$ with the Green function of the [four-dimensional Neumann estimate](critical_mass_maxwell_neumann_edge.md). Reorder the Schur basis with all $\operatorname{Re}z_j\le b_1/\beta$ first and write $\Pi$ for their orthogonal span projection. Its rank equals twice the number of Pfaffian roots in the half-plane $\operatorname{Re}m\ge-b_1/\beta$. Since its diagonal Schur entries have those real parts,
$$
 \operatorname{Tr}(\Pi W)\le (b_1/\beta)\operatorname{Tr}\Pi,\qquad
 W\ge(b_2/\beta)(I-\mathbf1_{[0,b_2/\beta]}(W)).
$$
Taking the trace against $\Pi$ in the second inequality proves
$$
 2(1-b_1/b_2)\#\{P(m)=0:\operatorname{Re}m\ge-b_1/\beta\}
             \le\operatorname{Tr}\mathbf1_{[0,b_2/\beta]}(W).
$$
The Neumann estimate implies that this entire half-plane contains $o(V/\beta^2)$ roots in expectation under the normalized absolute vacuum or the complete degree-$2j$ comass for any $j=o(V)$ and any vanishing real sea mass. For each $a>0$ the unnormalized comass weight of at least $aV/\beta^2$ roots, divided by the signed sea vacuum, is at most $e^{-c_a V}$ at all large $N$. These statements include algebraic multiplicities of nonreal roots. Their total depth $\sum_m(b_1/\beta+\operatorname{Re}m)_+$ has expectation $o(V/\beta^3)$ and the same exponential upper tail at fixed positive multiples of $V/\beta^3$, since each depth is at most $b_1/\beta$. The bound permits a first real Pfaffian zero in the half-plane.
