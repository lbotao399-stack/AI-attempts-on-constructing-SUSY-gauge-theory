# Magnetic spectator dependence on the matched October lattices

Use the same two point-split magnetic current columns $s,t'$, magnetic mass column $h$ and two spin projections as in the [finite October matching calculation](funded_magnetic_ward_match.md). At separation $r e_3$ in the rescaled coordinates, now retain all three magnetic spectator planes $23,31,12$. The barred spectator blade is the negative of its spatial Clifford blade. Write $c=1/(\pi^2r^4)$, $\tau=Rm$ and $\Delta=\Delta(r)$ for the massive scalar heat integral in that calculation. Divide out the three adjoint colors and $c$. Primes denote radial derivatives.

**The individual contractions.** For the unit radial vector with Cartesian coordinates $u_i$, the magnetic covariance for cyclic plane labels $l,j$ is $(2u_lu_j-\delta_{lj})/(\pi^2r^4)$. Differentiate before setting $u=e_3$. At the ray its $i$th derivative divided by $c$ is

$$
\frac{2\delta_{il}\delta_{j3}+2\delta_{l3}\delta_{ij}
       +4\delta_{lj}\delta_{i3}-12\delta_{i3}\delta_{l3}\delta_{j3}}{r}.
$$

The other derivative acts on the gluino contraction $\tau\Delta I-\gamma_3\Delta'$ on the ray. With the spin traces against $I$ and $\gamma_3$ in row order, each of the two transverse spectator blades $23,31$ gives the same matrix of columns $(s,t',h)$:

$$
\begin{pmatrix}
-\tau^2\Delta+3\Delta'/r &-\tau^2\Delta+4\Delta'/r&-\tau\Delta\\
\tau(2\Delta/r-\Delta')&\tau(2\Delta/r-\Delta')&-\Delta'
\end{pmatrix}.
$$

The longitudinal blade $12$ gives

$$
\begin{pmatrix}
\tau^2\Delta-\Delta'/r&2\Delta'/r&\tau\Delta\\
-\tau\Delta'&0&-\Delta'
\end{pmatrix}.
$$

These expressions use $\Delta''+3\Delta'/r=\tau^2\Delta$. The [symbolic replay](check_magnetic_spectators.py) differentiates the covariance and gluino matrices at general position and checks both projections for each spectator.

**The sum of the three magnetic spectators.** Put $x=-r\Delta'/\Delta$. Substitution $v=r^2/(4t)$ in the heat integral gives

$$
\Delta(r)=\frac{1}{4\pi^2r^2}\int_0^\infty
e^{-v-(\tau r)^2/(4v)}\,dv,\qquad x\ge2,\qquad x|_{\tau=0}=2 .
$$

The inequality follows by differentiating at nonzero $\tau$; the integral factor decreases with $r$. Also $x\to2$ as $\tau\to0$, since $a e^{-a}\le1$ and $a e^{-a}\to0$ for $a=(\tau r)^2/(4v)$ at every $v>0$. For the summed magnetic spectator the determinant of the last two columns in the same reduced units is

$$
-\frac{2\Delta^2}{r^3}
\left[2(x-1)(\tau r)^2+15x^2\right]<0 .
$$

Solving the two projected equations gives the following continuum values of the scaled fit:

$$
Rb=\frac{2\tau(x+1)((\tau r)^2+5x)}
 {2(x-1)(\tau r)^2+15x^2},\qquad
z=-\frac12+\frac{\tau r^2(Rb)}{2((\tau r)^2+5x)} .
$$

Thus $Rb$ has the sign of $\tau$, has unit derivative at $\tau=0$, and its only zero is at $\tau=0$, where $z=-1/2$. The finite-separation convergence and choice of thresholds in the [signed matching proof](funded_magnetic_ward_match.md) apply to the finite list of all three spectators at once. The determinant stays separated from zero and the summed fit changes sign along the exact gauge-matching path with caps $m=\pm1/R$. Consequently a mass on that path **exactly** solves the summed magnetic subtraction and matches all six pure Wilson means, with $Rm\to0$ and $z\to-1/2$. The isotropic averaged matching path gives the corresponding one-dial result.

**Failure of a common magnetic subtraction.** The longitudinal equations force $Rb=\tau$ and $z=1/2$ in the limit. Substituting that pair into the scalar projection for either transverse spectator leaves, per color,

$$
c\left(\frac{5\Delta'}{r}-\frac{\tau^2\Delta}{2}\right)<0 .
$$

At $\tau=0$ the residual is exactly $-5/(2\pi^4r^8)$ per color. More generally at $r=1$ and $|\tau|\le1$, the integral over $1\le v\le2$ gives $\Delta\ge e^{-9/4}/(4\pi^2)$. Together with $x\ge2$ this bounds the residual above by $-5e^{-9/4}/(2\pi^4)$. The same uniform column convergence excludes a single pair $(z,b)$ fitting all three spectator planes on these matched lattices for sufficiently large growing separations on the stated diagonal and $|Rm|\le1$. The two separately tuned mass zeros can have different mixing coefficients. Recovering a spectator-independent physical Ward mass requires the omitted current contributions. [Independent magnetic spectator review](funded_magnetic_spectators_review.md)

**The whole published coarse-target interval.** Fix the physical period and write $k$ for the RG cutoff, $N_k$ for the associated cubic lattice side. Use the true successful bare coupling $\beta_k(c)$ of the funded campaign for each coarse target $c$ in its original interval $I=[3\bar\beta/4,5\bar\beta/4]$, where $\bar\beta$ is the selected coarse coupling. Choose the central target $c_*=\bar\beta$ and set $\beta=\beta_k(c_*)$. The published scalar recursion, with the [funded response bound](uniform_bare_shooting.md), gives

$$
\sup_{c\in I}\left|\frac{\beta_k(c)}{\beta}-1\right|
\le \frac{(1+2^{-26})\,\bar\beta}{4\beta}\longrightarrow0 .
$$

At fixed cutoff the pure targets $(\beta/V)\langle E_P\rangle_{\mathrm g,\beta_k(c)}$ are real analytic in $c$ on a neighborhood of $I$. Here the subscript denotes the actual pure stiffness, and $V=N_k^4$. They converge uniformly on $I$ to $3/4$ by the pure pressure secants. The gauge comparison therefore confines every root on the chosen rectangle uniformly near unit multipliers for these targets as well. The fixed-separation proof and the diagonal choice of $L_{N_k}$ apply uniformly in $c$ by the same subsequence argument.

For either the summed magnetic spectator or the longitudinal one, use the two-row determinant $\det[s,t']$ as the mass residual. Each column is a finite Haar integral of Pfaffian cofactors divided by the positive signed partition, hence is real analytic in the real stiffnesses and mass. At any gauge match throughout the chosen cylinder the fitted determinant is negative for sufficiently large growing $R$ by the corresponding uniform estimate. Consequently $\det[s,t']=-b\det[t',h]$ has the sign of $b$ and vanishes exactly at $b=0$ there. On the two mass caps the signs are strictly negative and positive. The [product-degree argument](funded_isotropic_tuning.md) gives joint degree $+1$ for each $c\in I$.

At this cutoff and separation all the joint zeros in the closed cylinder times $I$ form a compact semianalytic set. Its finitely many connected components are compact and path connected. For each component, enclose its fiber at $c$ in an open subset of the gauge–mass box interior with closure disjoint from the other zero fibers and zero-free boundary. Compactness gives the same isolation for nearby $c$. Homotopy invariance makes the local degree constant there and hence on $I$. These degrees sum to $+1$, so at least one component meets every fiber. A path in that component between the endpoint fibers projects onto the whole coarse interval. Along it the six finite pure means match the **actual pure trajectory at its own $c$**, and the selected magnetic mass is exactly zero. There is one such path for each choice of spectator. This proves existence at each sufficiently fine cutoff and retains the source's entire interval of coarse targets. It gives no monotonicity of the path in $c$. [Independent coarse-interval review](funded_magnetic_coarse_arc_review.md)
