# Bounded gauge readouts containing electric faces at the single thermal spin seam

Use the original cubic adjoint Wilson–Majorana lattice with the single antiperiodic temporal seam, $g^2=K/\log N$, $\beta=4/g^2$, fixed $K>0$ and any $m_N\to0$. Let $j$ denote the spin of one spatial bond in the positive kinetic-cut thermal state and $d=2j+1$. In the original Haar normalization the electric eigenvalue is $\lambda_d=2e^{-\beta}I_d(\beta)/\beta$, with $I_d$ the modified Bessel function. For each $0<p<4$,

$$
 \mathbb E_{\rm el}(\lambda_1/\lambda_d)^p
                 \le \exp[C_{p,K}\beta^2\log(2+\beta)].                 \tag{1}
$$

The normalized **unconditioned signed gauge marginal** has total variation at most $\exp[C_K\beta^2\log(2+\beta)]$ for each of the following readouts: the fundamental normalized traces of up to three distinct temporal plaquettes in one slab, two temporal plaquette traces on arbitrary slabs, or one temporal plaquette trace jointly with all spatial gauge links on any one time slice. Tests on each indicated readout may be arbitrary bounded measurable joint functions. The bound has logarithm $o(N)$ including at $m=-b/\beta$ for every fixed $b>0$.

**Three further units of spin near a large bond.** Denote the chosen spatial bond by $e$ and condition here only on the joint spectrum of all spatial electric spins in the physical Hilbert space. At either endpoint the site Fock spin is at most two. Existence of the Gauss singlet therefore implies $\sum_{a\ne e}j_a\ge j_e-2$ over the five other incident bonds at that endpoint. The ten resulting bonds are distinct; their outer endpoints are also distinct for all sufficiently large cubic periods. Their total spin is at least $2j_e-4$. The five onward bonds at each of those ten outer endpoints have total spin at least the incoming spin minus two. No onward bond is one of the original eleven, and an onward bond can occur at most twice. Thus these distinct onward bonds have total spin at least $j_e-12$.

Fix an integer threshold $J$ with $j_e>2J$. Write $S_J$ for the connected component of bonds of spin greater than $J$ containing $e$, with adjacency by a common vertex. Removing first-layer spins at most $J$ discards at most $10J$. Restricting the second-layer estimate to the remaining first-layer endpoints discards at most $10J$ from its lower bound before division by two. Omitting onward bonds of spin at most $J$ costs at most $50J$. The surviving bonds in either layer belong to $S_J$. Subtracting $J$ on each of these at most sixty bonds yields, for an absolute $C_0$,

$$
 \sum_{a\in S_J\setminus\{e\}}(j_a-J)\ge3j_e-C_0(J+1).              \tag{2}
$$

**Choosing the level.** Fix $p<4$ and write $h=j_e$, $L_h=\log(h/\beta)$. Take a small fixed $\theta>0$ depending only on the margin $4-p$. For $h\ge C_{p,K}\beta^2$ use integer thresholds starting at $\lceil\theta h\rceil$, of spacing $D=\lceil A(\beta+\log(2+h))\rceil$, ending at or below $2\theta h$. Here $A$ is fixed sufficiently large. At two successive levels $J,J+D$ one has $|S_{J+D}|\ge |S_J|/2$. Otherwise the nonempty component shrinks by a factor greater than two at every interval, while its initial size is at most $3N^3$. Indeed the number of intervals exceeds $\log_2(3N^3)$ on increasing $C_{p,K}$, since $\log N=K\beta/4$ and $h/(\beta+\log(2+h))$ is increasing at large $h$. With $s=|S_J|$ and $U=\sum_{a\in S_J\setminus\{e\}}(j_a-J)$ this gives $U\ge D(s/2-1)$. For $s\le3$ use instead (2), and $D/h\to0$ uniformly in this range of $h$. Thus $U\ge c Ds$ at the chosen level.

**One-bond inverse electric weight.** For each specified labeled component the [physical clipping comparison](signed_electric_casimir_tail.md) before its last Bessel bound gives

$$
 \Pr(S_J,\{j_a\})\le \exp[C\beta s+C\sum_{a\in S_J}\log(2+j_a)]
      \prod_{a\in S_J}\frac{\lambda_{2j_a+1}}{\lambda_{2j_a^{\rm cap}+1}},
 \qquad j_a^{\rm cap}\in\{J,J+1/2\}.                                \tag{3}
$$

The cap preserves the integer or half-integer parity of each bond. In particular (3) retains all exterior Gauss sectors. On multiplying by $(\lambda_1/\lambda_{2h+1})^p$ the factor for $e$ becomes $(\lambda_1/\lambda_{2h+1})^{p-1}(\lambda_1/\lambda_{2j_e^{\rm cap}+1})$. It suffices to prove (1) for $3<p<4$, by monotonicity of moments. From the positive first Bessel series term and $I_1(\beta)\le e^\beta$ one has $\log(\lambda_1/\lambda_d)\le\beta+d\log_+(2d/\beta)$. Consequently the logarithm of this marked factor is at most

$$
 2h L_h\,[p-1+2\theta+o(1)] .                                       \tag{4}
$$

The error tends to zero uniformly for $h\ge C_{p,K}\beta^2$ as $N\to\infty$. Every remaining bond contributes at most $-2\log(4J/\beta)(j_a-J-1/2)$ to the logarithm of the product in (3), by $I_{k+1}/I_k\le\beta/[2(k+1)]$. Here $\log(4J/\beta)=L_h+O_\theta(1)$, and $\sum_{a\ne e}\log(2+j_a)\le s\log(2+J)+U/(2+J)$. The separate marked log is bounded by $C\log(2+h)$. Choose $\theta$ small so $p-1+2\theta<3-3C_0\theta$, and reserve a sufficiently small fixed fraction of $2L_h U$. By (2) the remainder pays (4) with a surplus $c_p hL_h$. Part of the reserve pays the other terms $Cs[\beta+\log(2+h)+L_h]+CU/(2+J)$ by $U\ge cDs$. Increasing $A$ and then $N$ leaves, for any prescribed fixed $C_1>0$, the bound

$$
 (\lambda_1/\lambda_{2h+1})^p\Pr(S_J,\{j_a\})
                    \le e^{-c_p hL_h-C_1s-U} .                        \tag{5}
$$

Every configuration with $j_e=h$ has such a level, so sum over all eligible thresholds (at most $2+h$). At fixed threshold the number of anchored components of size $s$ is bounded by $C_2^s$ by a doubled traversal of a spanning tree. Summing $e^{-U}$ over all half-integer excess labels other than the fixed marked bond costs at most $C_3^s$. Choose $C_1>\log(C_2 C_3)+1$. The right side is summable in $h$ and gives a uniform bound on the part of (1) with $h\ge C_{p,K}\beta^2$. Below that threshold the same positive Bessel series term bounds the integrand by the right side of (1). No sector or gauge event is removed from the thermal state.

**Original coordinate readouts.** At one electric mark, insertion of a bounded function of the plaquette trace gives the relative central convolution multiplier in spin $j$. It is integration against a signed measure $\nu_j$ on the trace coordinate whose lift to $SU(2)$ is

$$
  \frac{e^{-\beta(1-\operatorname{tr}_{\bf2}u/2)}\chi_j(u)}
       {(2j+1)\lambda_{2j+1}}\,du .                                 \tag{6}
$$

Here $du$ is probability Haar measure and $\chi_j$ the spin-$j$ character. Since $|\chi_j|\le2j+1$, its variation is at most $r_j=\lambda_1/\lambda_{2j+1}$. Central multipliers on distinct bonds of one slab commute. Their kinetic joint spin law is positive, so the joint total variation for $q\le3$ such faces is at most $\mathbb E\prod_{a\;\mathrm{marked\ bonds}}r_{j_a}\le\mathbb E r_j^q$ by Hölder and cubic invariance.

For two distinct slab times insert their positive kinetic spin projections $P_i,P_j$ in the original normalized transfer, with weights $p_i,p_j$ in its kinetic one-slice density $\rho$. Their joint trace before the signed measures (6) is bounded in modulus by $\sqrt{p_i p_j}$: Cauchy–Schwarz in the reflected thermal form $\operatorname{Tr}(\rho^{1-u}A^*\rho^u B)$ and the scalar inequality $a^{1-u}b^u\le(1-u)a+ub$ bound each projection's square by its probability at every real $0\le u\le1$. The same bound against any spatial-slice gauge multiplication of norm one is $\sqrt{p_i}$, using the polar unitary between cuts and their true half-step displacement. For the spatial gauge readout each scalar test may be gauge-averaged on its slice, since the temporal plaquette trace is invariant under all spacetime vertex gauges.

The two resulting variations are bounded respectively by $(\sum_i r_i\sqrt{p_i})^2$ and $\sum_i r_i\sqrt{p_i}$. For $i\le C_{p,K}\beta^2$ this sum costs at most $\exp[C_{p,K}\beta^2\log(2+\beta)]$. Above that threshold (5) summed over thresholds, labels and shapes gives $p_i r_i^p\le C e^{-c_p i\log(i/\beta)}$ with a fixed $3<p<4$ and $r_i\ge1$. The remaining sum is uniformly finite. The expansions follow first on rectangle tests from the original one-link kernel and the spectral projections, with trace-class smoothing by the unmarked transfers at finite cutoff. Equivalently truncate the central convolution in spin in each marked electric step: its Fourier multipliers tend uniformly to zero at high spin because its bounded Haar kernel is square-integrable, so the truncated marked transfer tends in operator norm to the physical insertion. Absolute summability of the displayed measure bounds and rectangle uniqueness extend the estimates to every bounded joint test on these readouts. They do not give uniformly bounded variation on a general four-dimensional box.
