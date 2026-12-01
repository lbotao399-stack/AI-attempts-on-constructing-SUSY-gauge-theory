# Finite transfer matrices for the full bare spinor Ward identity

Independent calculation by OpenAI Codex. Work on the original compact $SU(2)$ Wilson–Majorana thermal torus with $N$ sites per direction, $|m|\le 1/2592$ and $\beta=4/g^2=4\log N/K_0$, for fixed $K_0>0$. Take a fixed number of individually gauge-invariant words in adjoint gluinos and in matrix entries of the fundamental links and their inverses. Their degrees and support radii in lattice units are bounded independently of $N$. The positions may vary. Scalar coefficients, including tests and field normalization factors, may grow polynomially in $N$.

Every original term of the [spinor Ward identity (19)–(22)](../stage30_20261124/wilson/ward/current_and_ward.md) with sources of this class admits absolute normalized error at most $C_D N^{-D}$ for any fixed $D>0$ after projecting every kinetic spatial bond to spin labels $l\le L=\lceil A_D\beta\rceil$. Here $l$ is twice its spin. The cutoff constant can be chosen uniformly over the source positions and a polynomial number of such summands with fixed degree and radius. The approximation includes coincident and adjacent times.

## Time cuts and charge comparison

Expand the finite link polynomials into tensor contractions. A fundamental temporal matrix on a slab carries a spin-$1/2$ static leg at its spatial site; an inverse carries its dual with the indices reversed. An adjoint temporal matrix is represented by its spin-one leg. Integrating the temporal links projects onto the sitewise invariant part of the kinetic gauge–Fock space tensor these static representations. This is the Haar identity $\int D(g)\,dg=P_{\rm inv}$ applied to the tensor product, including the original action on the spatial links and gluinos. Each tensor product on a single site decomposes into finitely many spins, bounded by a fixed $J$. Finite intertwiners and representation multiplicities are retained at the adjoining spatial slices. A common decomposition into matrix elements may be summed back into intertwiners before taking invariant-space bounds.

At each spacetime vertex every retained invariant contraction has even fundamental parity, because the central element $-\mathbf1$ fixes gluinos and acts by a minus sign on every fundamental leg. For each word, summing those parities mod two over a time slab shows the total fundamental parity crossing a temporal cut is independent of its time. For large $N$ a bounded-radius word misses some temporal cut, so its crossing parity is even on every cut. A site's half-integer resultant spin has the parity of the number of fundamental legs there, independently of the recoupling channel. Pair half-integer endpoints *within each word* on each cut using nearest-neighbor spatial paths of total length bounded in terms of its degree and radius. Take the union mod two. Overlapping paths cancel by parity, including when distinct words have endpoints at the same site. Distant individual words need no strings joining their supports. A nonlocal open transport or a temporally winding source would require its own comparison.

For slab sector $s$ let $T_s$ be the restriction of $T\otimes\mathbf1$ to that invariant space, $T=K^{1/2}vF K^{1/2}$ the original uncharged transfer, and $Z_s=\operatorname{Tr}T_s^N$. Here $K$ is the temporal kinetic convolution and $vF$ is the positive spatial Wilson and Fock multiplication. Two estimates from the [screening proof (25)–(30)](screening.md) extend to these sectors:

$$
\|T_s\|_N=Z_s^{1/N}\le e^{C\beta}\|T\|_N,
\qquad
\frac{\|T_s^{1/2}(1-P_s)T_s^{1/2}\|_N}{\|T_s\|_N}
\le C N^3e^{-c u_{L+1}} .
$$

Here $\|\cdot\|_N$ is Schatten norm and $P_s$ cuts all spatial labels at $L$ in sector $s$. The kinetic cost is $u_l=\log(\lambda_0/\lambda_l)$ for the original one-link convolution eigenvalue $\lambda_l$. In the fixed-sector proof of the second estimate, the interior complement spin is at most $2+J$. The alternate labels preserve all original bond parities. The comparison for a fixed label assignment bounds the fully repeated trace before the first application of Hölder. Summing the positive root-Schatten bounds over the first good tile region therefore proves (29) in this same sector. Apply it to each of the $3N^3$ possible violated spatial bonds and sum by positive order. The use of the fully repeated trace is essential at one-step gaps.

For the first estimate, include all paired paths and their endpoint sites in the detached tile region of (30); take neighboring tiles so every charged site is interior. Its size is bounded uniformly. In the source sector first restrict those internal labels to energy at most $C\beta$ on the kinetic slice. The fixed-sector tail gives probability at least $1/2$ and time replication bounds the necessary full source partition by $2^N$ times the compressed source partition. Compare it to the full vacuum partition in each *common* exterior irrep block. In the replacement labels of (30) flip the old internal edge parity precisely on the chosen paths. The incident parity changes at exactly the sites with half-integer static spin. Within each tile use the large common even label $H$ plus the new parity, and off its tiles use just the new parity. With $H\ge2+\max(q_v+J)$ on the tile, the three comparable tile legs satisfy the singlet polygon inequalities. At the boundary $q_v$ has the same upper bound by the incident original spins since every changed charge is interior. The replacement energy, the count of original assignments, their multiplicities and all detached factors therefore have the same $e^{C\beta N}$ cost as (30). The argument allows either direction and gives positivity in each compatible sector. A bounded number of recoupling multiplicities changes only the constant.

## Exact row and cutoff error

Put $G_s=(vF\otimes\mathbf1_s)^{1/2}(K\otimes\mathbf1_s)^{1/2}=U_sT_s^{1/2}$ in its projected space. The polar isometry is unitary since both factors are injective with dense range at fixed cutoff and preserve the invariant space. On a time slice between sectors $t$ at the input and $s$ at the output use the joint ordered Berezin row, including all spin and spatial-link coefficients. After removing the two square roots of $F$, its relative multiplication is $H_{st}$. Each spatial matrix entry is bounded on the compact group and the [fixed-degree relative coherent row bound (8)](../stage35_20261124/sources/physical_resolution_transfer_bound.md) is uniform at the stated masses. Tensoring with bounded static intertwiners, or restricting to invariant sectors, preserves the fixed-degree bound $\|H_{st}\|\le C$ before scalar test factors. Its exact original transfer row is

$$
W_{st}=G_s^\dagger H_{st}G_t
       =T_s^{1/2}U_s^\dagger H_{st}U_tT_t^{1/2}.
$$

The finite sign of the joint Berezin polynomial is fixed before making this factorization. No factorization of same-time gluino rows is needed. At adjacent times the original temporal link occurs in a single static tensor product, retaining every repeated appearance in different leaves.

Write $\delta^2=CN^3e^{-c u_{L+1}}$. Since $\|(1-P_s)T_s^{1/2}\|_{2N}^2=\|T_s^{1/2}(1-P_s)T_s^{1/2}\|_N$, rectangular Schatten Hölder gives

$$
\begin{aligned}
\|W_{st}\|_N
 &\le \|H_{st}\|\sqrt{\|T_s\|_N\|T_t\|_N},\\
\|W_{st}-P_sW_{st}P_t\|_N
 &\le 2\delta\|H_{st}\|\sqrt{\|T_s\|_N\|T_t\|_N}.
\end{aligned}
$$

These estimates include an unmarked ordinary row $T$. There are $N$ rows, while the number of charged slabs and the number of nontrivial coherent rows are bounded by the total word degree, regardless of their separation. Telescoping their cyclic trace, applying Schatten Hölder with exponent $N$ on each row, and dividing by $Z=\|T\|_N^N$ costs at most $CN\delta e^{C\beta}$ times the given scalar test factors. With no sources the same argument gives $|Z_L/Z-1|\le 2N\delta$ for the compressed vacuum partition $Z_L$, by the telescoping sum using contractivity of compression. Replacing $Z$ by $Z_L$ likewise costs a polynomial times $\delta$. Since $u_l\ge c l\log(1+l/\beta)$ above a fixed multiple of $\beta$, increasing $A_D$ absorbs every fixed polynomial and every fixed-sector cost on the given trajectory.

## Original supersymmetry sources

In (19), the gauge force, clover shifts, mass, Wilson hopping and differentiated hopping are finite matrix polynomials. A left derivative of a matrix inserts the prescribed generator, and one of an inverse inserts that generator with the original minus sign and order. In (21) apply $Q_\xi$ to the *original* source by (15) and the graded Leibniz rule, including variations of transporters, both gluino endpoints, and external odd tags as in (22). The differentiated words retain uniformly bounded radius and degree for fixed source order. The local antiperiodic test spinor and the continued finite difference across the seam remain in every coefficient. An unmarked cut exists for large $N$ at this fixed total degree; using a different cut entails the original fermionic continuation signs.

Thus the three terms in (21), including its complete defect and every source contact, can be evaluated from the same compressed sectors to arbitrary inverse-power accuracy. This permits polynomially weighted sums over insertion sites. It is a coefficientwise approximation of the original first variation. It supplies no derivation acting on the compressed variables, no bound forcing the renormalized defect to vanish, and no higher-ghost quantum master equation.
