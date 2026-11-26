# The regulator and the side of the bare Wilson torus

Fix a simple October gauge group $G$, its adjoint Casimir $C_A=G.\mathrm{casimir}>0$, one color $b$, and a fixed bare Wilson action $H$ satisfying $H.\mathrm{grey}$ and $H.\mathrm{fees}(\sigma,M)$ with $\sigma>0$. Use continuous external momentum $t e_0$, polarization $(\mathrm{coord}(1),b)$, and the ordinary second derivative at $t=0$. In the notation of the [bare-channel calculation](bare_vector_bubble_logarithm.md), the determinant weights for $B_v,B_g,T_v,T_g$ are $-1/4,1/2,1/4,-1/2$. Every sum below takes real parts and uses the actual grid weight $1/n^4$ on the torus of side $n$.

Let $h=2\pi/n$ and $\rho=\max(\mu,h)$, where $0<\mu\le1/4$ and $n\ge26$. Write $S_{n,\mu}$ for the sum of the four weighted channels. The fixed number $d=-C_A/2$ is one quarter of the real second derivative of the unregulated vector arch in the [zero-mode calculation](axial_zero_tadpole_review.md). There exists a finite constant $K$, independent of $n,\mu$, such that

$$
\left|S_{n,\mu}
 +\frac{11C_A}{24\pi^2}\log(1/\rho)
 +\frac{4C_A}{(n\mu)^4}
 -\frac{d}{n^4\mu^2}\right|\le K .
$$

**Nonzero momenta.** The grid is $k=h\,\mathrm{lift}(p)$, where $p$ runs over the $n^4$ four-component periodic residues. Its centered representative in each coordinate lies in $(-n/2,n/2]$. Write $r=|k|$. For the total real integrand the October pointwise comparison on $\mu\le r\le1$ uses the pole
$$
\mathrm{poleVec}(G,k)=4C_A\big(k_1^2r^{-6}-4k_1^2k_0^2r^{-8}-r^{-4}\big).
$$
The raw ghost pole is $U(k)=4C_A(-2k_1^2r^{-6}+8k_1^2k_0^2r^{-8})$. The following bounds hold on this annulus for fixed nonnegative constants $D,B,K_G,C_G$. The last two rows concern raw derivatives. [Total comparison and its source hypotheses](OctoberMomentumShell.lean) · [Ghost comparison](OctoberGhostAnnulusPhysical.lean) · [Trigonometric remainder](OctoberGhostDiscretization.lean) · [Tadpole comparison](OctoberBareVectorTadpole.lean)

| Integrand | Homogeneous term | Bound for the absolute difference |
|---|---|---|
| Total | $\mathrm{poleVec}(G,k)$ | $D(r^{-3}+\mu^2r^{-6})$ |
| $B_g$ | $U(k)$ | $616 C_A r^{-2}+C_G\mu^{20}r^{-24}$ |
| $T_v$ | $0$ | $B r^{-2}+4K_G\mu^{20}r^{-24}$ |
| $T_g$ | $0$ | $K_G\mu^{20}r^{-24}$ |

Each channel satisfies the full-cube bound $A/(r+\mu)^4$ for one fixed $A$. For $0<r\le2\rho$, the denominator is at least $\rho^4$ and there are at most $(1+4\rho/h)^4$ centers. Thus the sum with weight $h^4$ is at most $625A$. For $r>1$ the same sum is at most $(2\pi)^4 A$. [Full-cube bounds and continuity](OctoberBareBlochCube.lean)

For $2\rho<r\le1$ use shells $L<r\le2L$ with $L=2^{j+1}\rho$, $j\ge0$, $L<1$. Each contains at most $(5L/h)^4$ grid points. For $s=2,3$, and separately for $q=2,20$, summing the geometric series gives
$$
h^4\sum_{\substack{2\rho<r\le1\\\mathrm{grid}}}r^{-s}
 \le\frac{625}{1-2^{-(4-s)}},\qquad
h^4\sum_{\substack{2\rho<r\le1\\\mathrm{grid}}}
 \frac{\mu^q}{r^{4+q}}\le\frac{625}{2^q-1}.
$$

For either displayed pole $P$, differentiation gives $|P(k)|\le C r^{-4}$ and $|\nabla P(k)|\le C' r^{-5}$. The Euclidean radius of a four-dimensional grid cell of side $h$ is $h$. The error in replacing the pole at each center by its cell average is therefore bounded by $32 C'h r^{-5}$. The shell count gives $h^5\sum r^{-5}\le625h/\rho\le625$, on the same shells. These cells lie inside $(-\pi,\pi)^4$. Their union differs from $\rho<|k|\le1$ only in the bands $[\rho,3\rho]$ and $[1-h,1+h]$. The integral of the absolute pole there is at most $2\pi^2 C\log5$. Finally $1/n^4=h^4/(2\pi)^4$. [Independent ghost cubature with constants](ghost_grid_scale_scope_review.md)

The source angular means of $k_1^2/r^2$ and $k_1^2k_0^2/r^4$ on the unit three-sphere are $1/4$ and $1/24$. Its area is $2\pi^2$. Integration from $\rho$ to one yields, for each nonzero-grid sum, the following coefficient of $\log(1/\rho)$ with a bounded remainder.
$$
\begin{array}{c|rrrr|c}
 &-B_v/4&B_g/2&T_v/4&-T_g/2&\text{total}\\ \hline
24\pi^2\,\times\,\text{coefficient}&-10C_A&-C_A&0&0&-11C_A .
\end{array}
$$
The vector entry follows by subtracting the three other entries from the total, using their pointwise determinant identity at the same Wilson action. At $k=0$ the weighted terms are $-4C_A/\mu^4,0,d/\mu^2,0$. Adding the zero mode with weight $1/n^4$ proves the inequality. [Angular integral](OctoberMomentumShell.lean) · [Determinant identity](OctoberBareVectorLogarithm.lean) · [Zero-mode calculation](bare_grid_zero_modes.md)

**Sharp scaling condition.** Let $\mu\downarrow0$ and let $n$ be arbitrary integers at least 26. Put $L=\log(1/\mu)$ and $x=(n\mu)^{-4}/L$. Division of the inequality gives
$$
\left|\frac{S_{n,\mu}}{L}
 +\frac{11 C_A}{24\pi^2}\frac{\log(1/\rho)}L
 +(4C_A-d\mu^2)x\right|\le\frac{K}{L}.
$$
Here $0\le\log(1/\rho)/L\le1$. If $x$ is bounded by $M>0$, then
$$
0\le L-\log(1/\rho)
 =\max\{0,\log(2\pi/(n\mu))\}
 \le\max\{0,\log(2\pi)+\tfrac14\log(ML)\}.
$$
Hence the ratio of logarithms tends to one. Conversely, a bounded $S_{n,\mu}/L$ forces $x$ to be bounded since $4C_A-d\mu^2\ge2C_A$ for all sufficiently small $\mu$. It follows that
$$
\frac{S_{n,\mu}}{\log(1/\mu)}\longrightarrow-\frac{11 C_A}{24\pi^2}
\quad\Longleftrightarrow\quad (n\mu)^4\log(1/\mu)\longrightarrow\infty.
$$
At $x\to x_0<\infty$ the limiting coefficient is $-11C_A/(24\pi^2)-4C_A x_0$. At $x\to\infty$ the normalized total tends to $-\infty$. For illustration, with the source's block regulator $\mu=1/L_{\rm block}$ and $n=L_{\rm block}\to\infty$, the unshifted coefficient is recovered. This calculation concerns the internal grid of the continuous external Taylor derivative. The three-external-mode observable has a distinct difference quotient. [Sharp three-mode result](measured_fourier_crossover.md)
