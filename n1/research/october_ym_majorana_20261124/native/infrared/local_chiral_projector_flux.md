# Local index transport for the sharp gluino spectral projection

Use the original periodic native gluino with any flat boundary phase, and either admissible gauge action. Work in fine units on the side-$N$ four-torus. Fix $A,\epsilon>0$. Let $b=N^{-A}$ and let $P_{\le b}^-$ and $P_{\le b}^+$ be the two chiral spectral projections of the absolute unshifted Dirac operator on $[0,b]$, including their full kernels. Use the original negative-minus-positive grading in which the adjoint index is $4q$. For any union $E$ of fine unit cells, let $|\partial E|$ count its faces shared with a cell outside $E$. For every admissible gauge field, at every sufficiently large $N$,
$$
 \left|4Q_0(E)-
 \operatorname{Tr}\left(1_E P_{\le b}^-\right)
 +\operatorname{Tr}\left(1_E P_{\le b}^+\right)\right|
      \le C_{A,\epsilon} N^\epsilon |\partial E|.                      \tag{1}
$$
The constant is independent of the set, field, boundary phase and total action. Each trace includes the spatial mass of every retained eigenfunction. The estimate controls the signed density itself.

**The fine boundary.** Convolve $1_E$ with a nonnegative smooth periodic bump of fixed fine radius less than $1/4$, of integral one. Call the result $f$. The difference from $1_E$ and all derivatives of $f$ are supported on at most $C|\partial E|$ patches of fixed fine size. All fixed derivative bounds and the multiplicity of an enlarged patch cover are independent of $E$. Admissibility gives uniformly bounded unshifted curvature in the original local frames. The diagonal trace of either low projector is bounded by a fixed constant, by $P_{\le b}^\pm\le e^{b^2}e^{-H^2}$ on its chirality and the time-one diagonal heat bound for the original selfadjoint Dirac operator $H$. Thus changing $1_E$ to $f$ costs at most $C|\partial E|$ in all three terms in (1). The [local heat-current calculation](physical_gluino_heat_current_resolution.md) integrated from time zero to one costs at most $C\int|\mathrm df|\le C|\partial E|$. It identifies $4\int f\,\mathrm dQ_0$ with the negative-minus-positive time-one heat trace against $f$ to that accuracy.

**Above the sharp cutoff.** Write $D$ for the positive-to-negative Weyl operator. On every dyadic singular band $[s,2s]$ above $b$, restricted at either endpoint as necessary, use its two projections $P_s,Q_s$. As in the [boundary rank proof](physical_index_boundary_rank.md),
$$
     \|Q_s[D,f]P_s\|\le 4s .
$$
For all bands between $b$ and $T=\sqrt{12\log N}$, approximate the image of $[D,f]P_{\le T}^+$ on each boundary patch by Fourier modes of norm at most $N^{\epsilon/8}$. In four dimensions their joint rank is at most $C|\partial E|N^{\epsilon/2}$. For each integer $j$ the operator error is at most $C_j N^{-j\epsilon/8}(1+T)^j$. Indeed the local elliptic $H^j$ estimates sum in squares over a bounded-overlap cover, including the insertions $[D,f]$ and the smooth chart cutoffs. A fixed $j>8(A+10)/\epsilon$ makes the error $\le N^{-A-8}$. These constants also apply for disconnected boundaries. Up to that rank the singular values of the compressed commutator are at most $4s$, and all subsequent singular values are at most the operator error. Pairing against the polar inverse times the heat factor costs $1/s$ on this band. Summing the $O_A(\log N)$ bands costs at most
$$
 C_A |\partial E|N^{\epsilon/2}\log N
 +N^{-8}\operatorname{rank}P_{\le T}^+ .
$$
The rank is at most $C N^4(1+T)^4$ by the uniform local heat bound at time $(1+T)^{-2}$. The two heat tails above $T$ cost at most $C N^4 e^{-T^2/2}$. Both residual terms are bounded by a constant. For nonempty proper $E$ that constant is absorbed in the right side of (1).

**Below the cutoff.** On each positive singular energy $\lambda\le b$, changing the weight $e^{-\lambda^2}$ to one in the paired local supertrace gives the commutator pairing with weight $(1-e^{-\lambda^2})/\lambda\le b$. The zero modes have identical weights. Let $U$ be the boundary layer supporting $[D,f]$, of fine volume at most $C|\partial E|$. The trace norm on the entire low band is bounded by
$$
 \|P_{\le b}^-1_U\|_{\rm HS}\ \|[D,f]\|\
 \|1_U P_{\le b}^+\|_{\rm HS}\le C|\partial E| .
$$
Each squared Hilbert–Schmidt norm is the integral over $U$ of the corresponding bounded projector diagonal. The complete sharpening cost is therefore $Cb|\partial E|$, independently of the number of singular energies arbitrarily close to zero. This proves (1). At empty and full $E$ it holds with equality by the global index and exact cancellation of all nonzero pairs.

**Cellwise conservation.** Orient the nearest-neighbor faces once. There exist real fluxes on those faces, each of absolute value at most $C_{A,\epsilon}N^\epsilon$, whose outgoing minus incoming total at each cell equals its signed discrepancy in (1). Indeed attach a source to cells with positive discrepancy and a sink to cells with negative discrepancy, with capacities equal to their positive and negative masses. Give both orientations of every original face capacity $C_{A,\epsilon}N^\epsilon$. The total discrepancy vanishes. For a cut with original source-side cells $E$, its capacity minus the sum of all positive discrepancies is $C_{A,\epsilon}N^\epsilon |\partial E|$ minus the discrepancy of $E$, which is nonnegative by (1). The finite max-flow min-cut theorem saturates all source edges, and taking the net flow across each face gives the assertion. In particular a Lipschitz test on the physical torus has discrepancy at most $C_{A,\epsilon}N^{3+\epsilon}$ times its Lipschitz constant at fixed physical period, by summation by parts on cell values. Replacing a sampled test by the continuous test in its cell costs at most $C N^3$ times that same constant by the uniform local densities. This applies before gauge averaging and for both signs of topology.

**Mesoscopic charge in the true massless measures.** At $g_N^2=K/\log N$, put $V=N^4$ and take $0<\xi<1$. Allow any partition of the fine cells whose total number of boundary faces, counted with both adjacent parts, is at most $C V N^{-\xi}$. This includes grids of boxes with all sides between $N^\xi$ and $2N^\xi$. Let $X_N$ be the maximum over these partitions of the sum of the absolute local charges $|Q_0(E)|$ of their parts. The maximum is measurable because there are only finitely many partitions at each cutoff. For the actual massless law and for its [complete positive source norm](massless_finite_source_macroscopic_profile.md), provided the row count $h_N=o(V/\log N)$ and joint cell row norm $M_N$ grows at most polynomially, for each $u>0$,
$$
 \lim_{N\to\infty} V^{-1}\log\mathbb P\{X_N\ge u V/\log N\}=-\infty .
                                                                    \tag{2}
$$
The same upper holds with the norm numerator divided by the original massless partition $Z_0$, and hence for the total variation of any ordered coefficient of fixed degree against any bounded gauge spectator. All partitions in the supremum may depend on the gauge field. There is no charge conditioning. In particular (2) reaches the ordinary gauge-action scale $Vg_N^2$.

To prove it, sum (1) with $\epsilon=\xi/2$ over the parts. The sum of their absolute signed low spectral masses is at most the full sharp rank $n(N^{-A})$ because the two positive trace densities integrate to that rank. Uniformly over the partitions,
$$
 4X_N\le n(N^{-A})+ C_{A,\xi}V N^{-\xi/2}.
$$
Use equation (2) of the [bordered Pfaffian estimate](massless_finite_source_macroscopic_profile.md) with $b=N^{-A}$. The full action-weighted Haar integral divided by $Z_0$ costs at most $e^{C_K V}$ by the independent-plaquette upper and the rooted vacuum lower; their residual powers of $g_N$ and $N$ cost $o(V)$ in logarithm. The prefactor in the bordered estimate is at most $e^{C' V}$ independent of $A$. The stated row growth gives $h_N\log(1+tM_N^2)=o(V)$ for each fixed positive exterior weight $t$. On the event in (2) the logarithm of the small-singular factor is bounded above by $-2Au V+o_A(V)$. The logarithm of the norm numerator divided by $Z_0$, per unit $V$, is thus at most $C_K'-2Au+o_A(1)$. The norm partition is at least $Z_0$ by its degree-zero coefficient. Since $A$ is any fixed positive number, (2) follows.

The corresponding positive laws also satisfy, at every fixed $\tau\ge0$,
$$
           \lim_{N\to\infty}V^{-1}\log\mathbb E\, N^{\tau X_N}=0 .       \tag{3}
$$
On $X_N<uV/\log N$ the integrand is bounded by $e^{\tau uV}$. On the complement retain the dependence on $X_N$ in the same pointwise calculation. For fixed $A>\tau$ the upper after inserting $N^{\tau X_N}$ has logarithm at most $C_K' V-(2A-\tau)X_N\log N+o_A(V)$. Indeed $n-h_N\ge4X_N-o_A(V/\log N)$, and the extra $\log C$ from $Cb$ can either be retained in $2A-\tau-2\log C/\log N$ or absorbed by increasing the constant multiplying $V$, since the full rank is at most $CV$. Choose $A$ large enough at this fixed $u$ to make the latter event exponentially negligible, then send $u$ to zero. Positivity gives the reverse bound one. In particular all positive moments of $X_N\log N/V$ tend to zero under these normalized laws. This estimate concerns charge measured on growing collections of cells. The massless infrared source integral on topologically neutral fields still enters C14.
