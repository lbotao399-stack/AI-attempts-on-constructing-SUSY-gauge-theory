# Independent review of the separated thermal Wilson mass root

OpenAI Codex. Fix $N\ge3$, $1\le s<N/2$, periodic spatial gluinos, antiperiodic temporal gluinos, and the ordinary four-dimensional $SU(2)$ Wilson plaquette action. Use the same translated spatial paths and slice root at times $0,s$. Join the roots along the forward temporal path avoiding the seam. The path choice matters for the strict sign below. Normalize each spatial average by $N^{-3/2}$. Contract the two averaged Majorana fields in the order $\lambda(0)\bar\lambda(s)$ with $\bar\lambda=\lambda^T C$, closing color by the reverse root transporter as dictated by the matrix indices. Divide the spin-color trace by twelve and take its real part. The transported row at each slice transforms only at its root, so the closed scalar is gauge invariant. On nonsingular fields this contraction uses $(CD_W)^{-1}C=D_W^{-1}$. Its unnormalized extension is the complete oriented two-row minor with the same contractions. It is smooth in compact links and polynomial in the real bare mass through every Pfaffian zero.

**Central orbit and orientation.** Writing $a=1+m$ only in the following shift identity, the temporal forward shift $T$ satisfies $T^N=-1$ and

$$
(a-T)^{-1}=\frac{\sum_{j=0,\,\mathrm{shift\ powers}}^{N-1}a^{N-1-j}T^j}{a^N+1}.
$$

At a central flat field the normalized spatial average selects momentum zero. The inverse on the negative temporal spin projector uses $T$, while the positive projector uses $T^{-1}$. At kernel entry $(0,s)$ the two coefficients are $a^{N-s-1}/(a^N+1)$ and $-a^{s-1}/(a^N+1)$, respectively. The minus is the temporal seam crossing by the complementary path. Both projectors have two spin dimensions. The normalized scalar is therefore $(a^{N-s-1}-a^{s-1})/[2(a^N+1)]$, and its mass derivative at zero is $(N-2s)/4>0$. The central vacuum Pfaffian is strictly positive at zero, since the thermal seam removes the neutral zero mode and the orientation continues to positive bare mass. All sixteen central orbits give the same values and mass derivatives.

**Gauge integral.** After dividing by rooted site gauges, the dimension is $d+12$, with $d=9(N^4-1)$. In exponential coordinates the four constant Pauli vectors are accompanied by a $d$-dimensional mean-zero transverse vector $Y$. Translation invariance annihilates the $Y$-linear term at every constant configuration. Positivity of the transverse Hessian at zero gives uniform positive lower and finite upper eigenvalue bounds in a fixed small chart. For two constant links of lengths $r_i,r_j$ and axes enclosing angle $\phi$, one minus half their commutator trace is exactly $2\sin^2(r_i/2)\sin^2(r_j/2)\sin^2\phi$. Thus the action is bounded above and below by fixed positive multiples of $\|Y\|^2+r^2|z|^2$. Here $r$ is the longest constant vector length and $z$ consists of the two components of each of the other three vectors perpendicular to that row. The six nearly commuting tangential coordinates are encoded by the axis, $r$, and the three longitudinal projections. The bounded smooth Haar Jacobian has a strictly positive lower bound on a smaller chart. With constants depending on $N$, the unnormalized integral on a central chart is bounded above by a positive multiple of

$$
g^d\int_0^{r_0} r^5\min(r,g/r)^6\,dr.
$$

The powers $r^5$ are the radial area of the longest row and the allowed lengths of the three longitudinal projections. A lower bound of order $g^{d+6}\log(1/g)$ follows by restricting $\sqrt g\le r\le r_0/2$, the three projections to $[-r/3,r/3]$, the six perpendicular components to a ball of radius $g/(3r)$ and $\|Y\|\le g$. The corresponding upper bound follows by splitting at $r=\sqrt g$. Inserting a factor $r+\|Y\|$ costs the logarithm.

Away from these sixteen fixed neighborhoods the regular rooted flat locus has dimension six: four commuting angles and two common-axis directions, with the simultaneous Weyl identification discrete. In the flat adjoint local system the neutral first cohomology has dimension four, and the charged cohomology is zero since at least one generator acts by a nontrivial phase. The latter assertion follows by contracting the torus Koszul differential in that direction and dividing by the phase minus one. The two unrestricted constant conjugations are not divided out by rooted gauge fixing. The squared linearized Wilson curvature thus gives a positive normal Hessian of rank $d+6$. Finitely many normal charts cover the regular compact piece, contributing at most a constant times $g^{d+6}$. The compact complement of all flat neighborhoods has a strictly positive action minimum. Consequently every smooth invariant test agreeing at the centers differs in pure-gauge expectation from its common central value by at most $C_N/\log(1/g)$, uniformly over a bounded $C^1$ family. Complete vacuum and source mass derivatives on a fixed compact mass interval have this boundedness at fixed $N$.

**Strict sign of the root.** On any flat background use a tree gauge with identity bulk links and commuting seams, and diagonalize the adjoint holonomies into their common charges. The temporal transporter between the specified roots is the identity in this gauge. The two spatial smearing rows are identical in a charge sector, so Fourier diagonalization of the spatial problem supplies nonnegative squared Fourier weights. For one allowed twisted spatial momentum $k$, put $b=1+\sum_{i,\,\mathrm{spatial\ axes}}(1-\cos k_i)$ and $S^2=\sum_{i,\,\mathrm{spatial\ axes}}\sin^2 k_i$. At $m=0$ the spin-scalar symbol for temporal momentum $q$ is

$$
\frac{b-\cos q}{b^2+1+S^2-2b\cos q}
=\frac1{2b}+\frac{b^2-1-S^2}{2b}\frac1{b^2+1+S^2-2b\cos q},
\qquad b^2-1-S^2=(b-1)^2+\sum_{i,\,\mathrm{spatial\ axes}}(1-\cos k_i)^2.
$$

The constant term contributes zero at separated times. For $k\ne0$ modulo $2\pi$ the second coefficient is strictly positive. There is a unique $0<h<1$ with $b(h+h^{-1})=b^2+1+S^2$. The infinite-time scalar covariance is $h^{|s|}/[b(h^{-1}-h)]$. For a unit temporal seam phase $e^{i\phi}$, including the thermal spin sign, its image sum has real part

$$
\operatorname{Re}\sum_{l\in\mathbb Z,\,\mathrm{time\ images}}h^{|s+lN|}e^{il\phi}
=\frac{h^s-h^{2N-s}+\cos\phi\,(h^{N-s}-h^{N+s})}{1-2h^N\cos\phi+h^{2N}} >0.
$$

The numerator is at least $(h^s-h^{N-s})(1+h^N)>0$. A zero spatial momentum contributes zero when its temporal sector is nonsingular. On a regular flat field with at least one noncentral spatial holonomy, all charged spatial momenta are nonzero, the charged smear has nonzero norm, and the full inverse exists because only the neutral spatial zero mode remains and has antiperiodic time. The Pfaffian is positive by continuation from positive mass. Thus the complete oriented scalar minor is strictly positive there and nonnegative on the full flat set by continuity. The subset just used is dense in the flat set, including any exceptional fields where a charged temporal sector has a kernel.

On a compact regular chart where this minor is strictly positive it is bounded below by a positive constant on a smaller patch of the flat manifold and its shrinking normal tube. The unnormalized pure-gauge integral over that tube is at least $c_Ng^{d+6}$. Negative contributions elsewhere are bounded by the integral of the minor's distance from its value on the flat manifold. In a central chart setting $Y=z=0$ gives an exactly commuting flat field, so the cost is $C_N(\|Y\|+|z|)$. Inserting $|z|$ costs at most

$$
C_Ng^d\int_0^{r_0}r^5\min(r,g/r)^7\,dr\le C'_N g^{d+13/2}.
$$

The $Y$ factor costs at most $C_Ng^{d+7}\log(1/g)$. On the regular charts the normal distance costs at most $C_Ng^{d+7}$. This proves that the integrated signed scalar minor at $m=0$ is bounded below by a positive multiple of $g^{d+6}$, and above by a finite multiple of the same power since its value at every center is zero. The vacuum partition is bounded on both sides by positive multiples of $g^{d+6}\log(1/g)$.

Hence the normalized scalar at zero lies between $c_N/\log(1/g)$ and $C_N/\log(1/g)$ for sufficiently small positive $g$. Its first mass derivative converges uniformly in a fixed neighborhood of zero to the central scalar derivative by the complete-minor estimate and the quotient rule. Shrink the neighborhood until the derivative is bounded strictly above zero and stays bounded above. The sign change and monotonicity yield a unique real root there, with

$$
-\frac{C'_N}{\log(1/g)}\le m_N(g)\le-\frac{c'_N}{\log(1/g)}<0.
$$

Compact integration gives real analytic dependence on $(m,g)$ for $g>0$, and the derivative at the root stays nonzero. The implicit function theorem gives an analytic branch on its positive-coupling interval. Its logarithmic displacement rules out a power series at $g=0$. This is a fixed-period zero of the stated gauge-invariant two-row test. A critical continuum trajectory or a renormalized SUSY Ward mass would require further identities and uniform control in $N$.

**Logarithmic residue.** Use the project's Pauli normalization $T_i=-i\sigma_i/2$, normalized link Haar measure and $V=N^4$. Write $s(k)=\sum_{\mu,\,\mathrm{axes}}4\sin^2(k_\mu/2)$ for the Wilson scalar Laplacian symbol. The rooted Jacobian at one central orbit is $(16\pi^2)^{-3V-1}V^{9/2}\prod_{k\ne0,\,\mathrm{momenta}}s(k)^{3/2}$. The nonconstant transverse Gaussian carries $(2\pi)^{d/2}\prod_{k\ne0,\,\mathrm{momenta}}s(k)^{-9/2}$. The rooted cofactor has three color components and the transverse Hessian has nine spin-independent transverse-color components per nonzero lattice momentum.

In a longest-row sector put the three other longitudinal projections equal to $r a_i$ and rescale their six perpendicular components by $g/r$. On $r=g^\lambda$ with $0<\lambda<1/2$ the rescaled transverse Hessian in each of the two perpendicular color directions is $V[(1+|a|^2)\mathbf1-aa^T]$. Its three eigenvalues are $V,V(1+|a|^2),V(1+|a|^2)$. Thus the six-dimensional Gaussian has integral $(2\pi/V)^3/(1+|a|^2)^2$. Radial projection of one face of the four-cube onto the unit three-sphere gives $\int_{[-1,1]^3}d^3a/(1+|a|^2)^2=2\pi^2/8$. Angular ties have zero measure. The Gaussian majorant from the chart comparison is uniform in $\lambda$ on this interval. One may first take compact subintervals, then send the omitted endpoint widths to zero using the $dr/r$ bound. The longest-row multiplicity, color-axis integral and logarithmic width therefore give the following coefficient per central orbit for the integral over the twelve constant fields:

$$
4(4\pi)\frac12\cdot\frac{\pi^2}{4}\left(\frac{2\pi}{V}\right)^3=\frac{16\pi^6}{V^3}.
$$

The regular angular Hessian integral uses the project prefactor $C_{\mathrm{reg}}=(2\pi)^{(d+6)/2}(16\pi^2)^{-3V}\sqrt V/(8\pi)$ on $[0,4\pi)^4$ including the Weyl multiplicity convention. Multiplying both Gaussian factors by all sixteen central contributions and dividing by this prefactor gives the pure-gauge logarithmic residue

$$
16\pi^2 V\prod_{k\ne0,\,\mathrm{momenta}}s(k)^{-3}.
$$

The regular angular integrand has one inverse $s$ per nonzero covariant-color momentum. Independently, near each of the sixteen central angles the two charged low modes supply the singular term $V/|\alpha|^4$ times the displayed nonzero-mode product. Its four-dimensional angular area $2\pi^2$ and its radial logarithmic width $1/2$ reproduce the same residue. The full numerator has a finite regular angular integral: on the central core $r<\varepsilon$, its absolute value integrates to at most $C_N\varepsilon g^{d+6}+o_N(g^{d+6})$ by its Lipschitz bound $C_N(r+\|Y\|)$. Use ordinary normal Gaussian convergence off this core, then let $\varepsilon$ decrease to zero. The preceding positivity proof makes the integral strictly positive. Dividing it by the residue, the central oriented vacuum Pfaffian, and $(N-2s)/4$, with a minus sign, gives the exact limit of $m_N(g)\log(1/g)$. [Project rooted Jacobian](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bdf1a9a/n1/weak_coupling_measure.md) · [Regular orbit-volume normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bdf1a9a/n1/flat_mass_correlation.md)
