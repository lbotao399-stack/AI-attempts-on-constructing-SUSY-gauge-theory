# A fieldwise spectral-count estimate and temporal propagation of small Wilson pairs

Fix a compact interval of valence masses $m>-1$ in the original four-dimensional adjoint Wilson matrix $D_m$. Let $n$ be the temporal extent, $V_s$ the spatial volume in fine lattice sites, and put $H_m=\gamma_5D_m$. On every gauge field and every real spin seam, uniformly in real energy $v$ and $0<h<1/2$,
$$
 \frac{\operatorname{Tr}\mathbf1_{[v-h,v+h]}(H_m)}{12 n V_s}
      \le \frac{C}{\log(1/h)}+\frac{C}{n}.                          \tag{1}
$$
For a unit spinor $\psi$ supported on $L$ consecutive temporal slices with at least two empty slices in the complementary arc, one also has
$$
             \|(H_m-v)\psi\|\ge c\exp(-C L)                         \tag{2}
$$
uniformly for bounded $v$. Thus a compact trial spinor producing a singular amplitude at most $\exp(-N^\alpha)$ at the physical mass $m=-b/\log N$, $b>0$, needs at least $cN^\alpha-C$ fine time slices. Exact zero vectors on a torus can occur; (2) restricts their temporal support.

**The winding coefficient.** Use $P_\pm=(1\pm\gamma_0)/2$ for the temporal spin projections and $r=6V_s$ for the dimension of either projected time slice. Insert a unit scalar $w$ in all forward temporal valence hops and $w^{-1}$ in all backward ones, keeping their original color transports and seam. The determinant of $D_m(w)-v\gamma_5$ is a Laurent polynomial of highest possible exponent $nr$. Each forward hop takes a minus input to a minus row with a unitary shift; a backward hop goes between plus slots. To obtain this exponent every minus row must select a forward hop, filling every minus column. All plus rows must then use their diagonal-in-time plus block. On each slice this block is the original $B_t=1+m+W_s(t)$, where $W_s(t)$ is the half covariant spatial Laplacian on that slice. The three spatial Dirac differences and the term $-v\gamma_5$ are off diagonal in $P_+,P_-$. Hence the modulus of the actual highest coefficient is
$$
                  \prod_{t\,\mathrm{time\ slices}}\det B_t
                       \ge (1+m)^{nr}.
$$
Here each $B_t$ is restricted to the plus slots. The determinant of the fully selected forward shifts has modulus one. Jensen's circle formula bounds the mean $\log|\det(D_m(w)-v\gamma_5)|$ below by $nr\log(1+m)$, without a gauge or sea average. In particular there is an angle realizing at least this lower bound. For $|w|=1$, $H_m(w)$ is Hermitian and its norm is at most $|4+m|+4$ by the four unitary directional hops. Multiplication by $\gamma_5$ preserves the determinant modulus. If the energy interval meets the enclosing spectrum all its determinants have individual eigenvalue factors at most a fixed $M>1$. At this angle each factor in the window decreases the log bound from $\log M$ by at least $\log(M/h)$. This gives the first term of (1) at that angle.

A scalar time-dependent unitary moves the phase to the single boundary seam as $w^n$. Returning that seam to its original value changes the Hermitian matrix by rank at most $2r$: the forward and backward seam differences each have only one projected slice of rows before the unitary left factor $\gamma_5$. Interval counts differ by at most twice this rank by interlacing. This proves (1). More precisely the same rank comparison, with singular values arranged increasingly, gives a uniform lower log product after discarding at most $2r$ smallest singular values of $D_m-v\gamma_5$. Indeed the remaining singular values dominate the first $12n V_s-2r$ singular values at the selected twist; its omitted largest $2r$ values are at most $M$. In particular the number of exact eigenvectors at *any one* energy is at most $2r$ (the twisted determinant is nonzero). Every thermodynamic limit of the normalized counting measures along arbitrary fields with $n\to\infty$ therefore has a continuous distribution function. This removes both the stiffness and the gauge-law factor in the [averaged estimate](wilson_absolute_spectral_concentration.md) on this valence mass range.

**Propagation through one slab.** Write $u_t=P_+\psi_t$, $v_t=P_-\psi_t$ in this paragraph, where $t$ labels a temporal slice and $U_t$ transports the slice at $t+1$ to that at $t$. If $f=(D_m-v\gamma_5)\psi$, the two projected row equations in temporal order are
$$
 B_t u_t+C_t v_t-U_{t-1}^*u_{t-1}=f_t^+,\qquad
 B_t v_t+C'_t u_t-U_t v_{t+1}=f_t^-.
$$
The spatial off-diagonal blocks $C_t,C'_t$ include $-v\gamma_5$. Their norms and those of $B_t$ are uniformly bounded. The norm of $B_t^{-1}$ is at most $(1+m)^{-1}$. Solve the first equation for $u_t$, then the second for $v_{t+1}$; both transports have norm one. For some fixed $K\ge2$ this gives
$$
 \|(u_t,v_{t+1})\|\le K\bigl(\|(u_{t-1},v_t)\|+\|f_t\|\bigr).
$$
Start on an empty slice with an empty predecessor, immediately before the supported interval. The initial pair there is zero. Iterating across the interval bounds all its spinor slots by $C K^{L+1}\sqrt{L+1}\|f\|$. Summing squared slice norms and enlarging $C$ in the exponential yields (2), since $\|f\|=\|(H_m-v)\psi\|$. For $v=0$ this controls the smallest possible residual of any time-supported original Wilson singular trial. The [BPST collar](critical_mass_local_pair_collar.md) realizes arbitrarily small pairs with support length bounded by $C|m|^{-1}[1+\log(1/(|m|h))]$ in its stated regime.
