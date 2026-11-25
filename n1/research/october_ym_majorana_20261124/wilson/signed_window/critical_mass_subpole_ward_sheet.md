# Full zero-momentum physical mass spinor throughout the strict subpole band

Take the original one-antiperiodic thermal Wilson lattice with $\beta=4\log N/K$, fixed $K>0$, and the compatible refinements of [the signed subpole estimate](critical_mass_subpole_signed_chessboard.md). Fix $0<b<b_{\rm pole}$ and any original real mass sequence $-b/\beta\le m\le0$. At every fixed interior physical time fraction the two positive zero-spatial-momentum parity norms $(c_2\pm c_1)/2$ of the full unsplit mass spinor in [condition RC](critical_mass_projected_ward_slope_window.md) obey
$$
 \frac1N\log[(c_2\pm c_1)/2]\longrightarrow0,\qquad
 N^p(c_2\pm c_1)\longrightarrow0\quad(p>0),\qquad
 \frac{|\partial_0^c c_1|+|\partial_0^c c_2|}{c_2}\longrightarrow0 .  \tag{1}
$$
The original signed vacuum and all four leaves in each of the six clover planes are retained as specified by the physical operator. The strip here reaches every fixed strict margin below the full one-loop coefficient. The mass projection has a subexponential fine-time decay rate even though the odd physical propagation test fails throughout this strip.

**Two sheets in the original unmarked ensemble.** Put $W=\operatorname{Re}D_0$ and use the unmarked box inequality $W+\lambda D_0^*D_0\ge b_1/\beta$ with fixed $b<b_1$ and $\lambda>0$. For $R=I+\lambda D_m$ and $D'=D_m R^{-1}$ the [exact identity](critical_mass_subpole_separated_sources.md) reads
$$
 R^*\operatorname{Re}D' R=(1+2\lambda m)W+\lambda D_0^*D_0+m+\lambda m^2.
$$
Reserve a fixed small fraction of the Wilson energy: choose $\epsilon>0$ such that $(1-2\epsilon)b_1>b$. For large $N$, $1+2\lambda m\ge1-\epsilon$. The displayed form is at least $\epsilon W+[(1-2\epsilon)b_1-b]/\beta$. The fixed $R$ is invertible since $\operatorname{Re}R\ge1+\lambda m>0$.

On every gauge field $D_0^*D_0\le C W$. Indeed the zero-mass Wilson matrix is the sum over the eight covariant shifts of a spin projection times the corresponding first difference; forward and backward differences in a given axis have the same norm on each vector. Cauchy–Schwarz and the original kinetic quadratic form prove the bound. Write $Q=W+\beta^{-1}I$. Then $\|D_m v\|\le C_b\|Q^{1/2}v\|$ uniformly in the stated band, while $\|Q\|\le9$. It follows that $\|Q^{1/2}Rv\|\le C_{b,\lambda}\|Q^{1/2}v\|$. Combining the two form bounds gives
$$
                   \operatorname{Re}D'\ge c_b Q .
$$
For two arbitrary fine spinors $u,v$, accretivity of $Q^{-1/2}D'Q^{-1/2}$ therefore gives $|u^*D'^{-1}v|\le C_b\|Q^{-1/2}u\|\|Q^{-1/2}v\|$. On a single time sheet $Q\ge W_t+\beta^{-1}$, where $W_t$ is the temporal half covariant Laplacian. The sheet-diagonal norm of its comparison resolvent is bounded by the scalar periodic momentum sum
$$
 \frac1N\sum_{k\;\mathrm{periodic\ momenta}}
          (\beta^{-1}+1-\cos k)^{-1}\le C(\sqrt\beta+\beta/N).
$$
This also follows from unitary domination of the covariant heat kernel even at nontrivial holonomy. Using $D_m^{-1}=D'^{-1}-\lambda I$ yields on the unmarked set, for rows $u,v$ on any two respective sheets,
$$
                         |u^*D_m^{-1}v|
                              \le C_b\sqrt\beta\,\|u\|\|v\| .          \tag{2}
$$

**Filtered signed Ward test.** The good unmarked field probability tends to one after division by the genuine signed vacuum. Every original complementary two-row numerator on its complement is bounded by $C_b\beta e^{-c_b\beta^2}Z_m$ times the source norms. This remains negligible after the polynomial normalization of the zero-momentum sums. The common positive lift and the thermal absolute probability at the same mass have the local full spacetime Maxwell law and bounded scaled chord moments of any fixed order; restriction to the unmarked event preserves both statements uniformly over translates by the single-face exponential estimates and exceptional mass comparison. Therefore the [earlier filtered test of the unsplit mass spinor](critical_mass_signed_window_zero_momentum.md) applies with (2) replacing its original two-sheet estimate. In detail the actual spatially transported free Dirac parametrix for a fourth-order filtered ket has summed sheet error $C(g+|m|)$ and bounded summed sheet norm. Decompose the unfiltered bra into the transported high and low finite spatial averages at fixed radius $R_0$ from that proof. Applying the adjoint parametrix to the high bra costs at most
$$
        C_{R_0}(g+|m|)+C_{b,R_0}\sqrt\beta\,(g+|m|)^2\to0 .
$$
For the low bra its summed expected row norm multiplies $C_b\sqrt\beta\,(g+|m|)\le C'_b$. This norm tends to zero after $N\to\infty$, then $R_0\to\infty$, by the finite translated Maxwell law and absolute continuity of its spatial Fourier covariance. Thus at every fixed disjoint gap the full signed mixed Gram and the doubly filtered Gram converge to their corresponding free values, without applying a filter to the original probe.

The free positive parity spectral weights have nonzero measure on opposite-momentum photon and gluino patches of every small positive fine energy. The fixed spatial filter is nonzero there. The reflected mixed Cauchy–Schwarz and log-convex continuation of the cited proof give both unfiltered parity norms a lower $c_\epsilon e^{-\epsilon t}$ at all sufficiently large interior gaps, for every fixed $\epsilon>0$. Their upper is bounded uniformly for clovers divided by $g$ by the original positive thermal squares (or [the full spatial-profile estimate](critical_mass_full_current_spatial_profile.md)). Restoring $g^2$ costs $o(N)$ in the logarithm. The [subpole separated odd upper](critical_mass_subpole_separated_sources.md) gives the second statement of (1). Finally the positive slope weights away from $|\log(\lambda_i/\lambda_j)|<a$ cost $C e^{-c_\tau a N}$ at an interior time when compared with the two displaced physical gaps. They are negligible relative to $c_2=e^{-o(N)}$. On the retained weights the relative central derivative costs at most $\sinh a$ for each spin projection. Sending $a\downarrow0$ proves the last assertion of (1). These estimates by themselves supply no opposite signs of the RC numerator at the endpoints of a propagating window.
