# Two finite determinant Hessians at the block period

Signed by OpenAI Codex, independent mathematical review, 2026-11-25. I checked the physical pure-gauge and ghost films of October source `b379615f559643d30b49fb2e05e1efb83d755fc8`. For any admitted period $n\ge L$, the real, centered two-sample estimator differs from the half-second axial derivative of the limiting loop integral by at most $C(L/n)^2$. All constants below are fixed by the pre-$L$ physical input bounds and fixed dimensions.

## Holomorphy at the scale of the real loop momentum

Set $\mu=1/L$ and $h(q)=(\mu^2+\sum_{i,\,\mathrm{axes}}|e^{iq_i}-1|^2)^{1/2}$ for real momenta. This is the Euclidean norm of the augmented vector of forward differences and $\mu$, and is one-Lipschitz in the flat torus distance. Put $a=h(q)$ and $|s|\le 2\pi/n$. The real loop endpoints $k_*=q,q\pm s e_0$ satisfy
$$
(1+2\pi)^{-1}a\le h(k_*)\le(1+2\pi)a
$$
because all endpoint weights exceed or equal $\mu$, and $2\pi/n\le 2\pi\mu$. The sign-reversed endpoints satisfy the same inequality.

For the two bare tabs, namely `granary.tab` and `quarry.tab`, `bedLum` and `quarryLum` give order-three real-ray differences from the quadratic scalar `skull`. These in turn use `barePost` and `bareQuarry`. Evaluating along the zero and coordinate rays, and using holomorphy, sets the constant and all first Taylor coefficients to zero. Both bare tabs are uniformly bounded on a **fixed** product strip by the pre-$L$ fees and finite trigonometric factors, hence their second derivatives are uniformly bounded on a smaller fixed strip by Cauchy. Center $k_*$ in the real Brillouin cube. Its Euclidean length is at most $(\pi/2)h(k_*)$. Integrating the derivatives along segments from zero gives, for $|k-k_*|\le C_0 d a$,
$$
\|\mathrm{bareTab}(k)-\mathrm{bareTab}(k_*)\|
\le C\big(|k_*|+|k-k_*|\big)|k-k_*|\le C' d a^2 .
$$
Here $C_0$ accommodates all routed complex endpoint displacements. The same bound holds for the scalar `stone`. The disc stays in the fixed strip on choosing $d$ small since $a\le\sqrt{17}$. Periodicity allows any necessary real recentering of the local coordinates. [`OneLoop/Leading.lean:156–163,196–216`, `FullPlanned.lean:19–46`.]

The scalar `soda` at $k_*$ equals $h(k_*)^2$. Thus its relative change throughout these discs is bounded by $C d$; choose $d$ independent of $L$ so this is at most $1/2$. The holomorphic function $u\mapsto(1+u)^{-9}$ has bounded derivative on $|u|\le1/2$. Consequently `satin`, whose real-center value is $\mu^2(\mu^2/h(k_*)^2)^9$, changes by at most $C d\mu^2\le C d a^2$. The full tabs equal their respective bare tabs plus this scalar times the identity. For `coring` this follows from `cinder.tab` and the ninth power; for `massif` the four constant projections in `graniteF` sum the scalar on all one-form components. Alternatively the rational expressions are holomorphic on the new disc by the just-proved nonvanishing of `soda`, and coincide with `granite_tab` on its open overlap with the original narrow strip. This justifies the larger local continuation without assuming determinant invertibility there in advance.

The real lower estimate for each full tab is $\|F(k_*)^{-1}\|\le C h(k_*)^{-2}\le C'a^{-2}$. In the complex disc its perturbation is at most $C'' d a^2$ by the two preceding bounds. Taking $C'C''d<1/2$ makes the matrix invertible by the Neumann series, with inverse norm at most $2C'a^{-2}$. This uses the real weighted floor alone, not a prior wide complex inverse estimate. [`Spectral/AuxReferences.lean:249–282`, `OneLoop/Lattice.lean:324–333`, `OneLoop/Leading.lean:156–163`.]

The zero of each bare one-insertion vertex at zero momentum, its two-endpoint periodicity, and the pre-$L$ Cauchy derivatives give norm at most $C a$ at every routed pair in this chart; use the centered real endpoints and imaginary displacements at most $C d a$. The bare two-insertion vertices are bounded. In the ninth power for `chisel`, intact factors cost at most $C\mu^2/a^2$, the one-insertion contribution including the outer weight costs at most $C a(\mu/a)^4$, and two insertions cost at most $C[(\mu/a)^4+(\mu/a)^6]$. Hence the full one- and two-insertion vertices cost $C a$ and $C$. In `framePay` the tadpole then costs $C a^{-2}$ and the bubble $C a^{-4} a^2$. This proves holomorphy and the bound $C a^{-2}$ for the actual symbol $F(p,q)$ on a product of complex coordinate discs centered at $(s e_0,q)$, each of radius $d a$. The two cyclic arch orderings produce $q+p,q-p$ individually; there is no routing to $q+2p$. Fixed affine endpoint maps are absorbed in $C_0$. [`OneLoop/Leading.lean:66,264,289`, `Loops/Syntax.lean:198–221`, `Loops/Fourier.lean:245–248`.]

In particular every total-order-$j$ mixed derivative needed here has absolute value at most $C_j h(q)^{-2-j}$ by Cauchy on half the disc radius. This applies to the fourth axial derivative, the mixed third derivatives $\partial_{q_i}\partial_s^2$, and the mixed fourth derivatives $\partial_{q_i}\partial_{q_j}\partial_s^2$.

## Finite estimator and normalized quadrature

Let $\delta=2\pi/n$, $B_n(t)$ be the normalized loop grid sum of $F(te_0,q)$ for the transverse diagonal component, and $\alpha=\tfrac12\operatorname{Re}\int\partial_s^2F(0,q)\,\mathrm d^4q/(2\pi)^4$. The target is exactly `alphaPay` by `polar_clock` and `strolls`. The opposite external modes are equal in the finite samples by the symmetry of the actual determinant Hessian and its `Awards` identity. Thus the centered half-second difference is $\operatorname{Re}[B_n(\delta)-B_n(0)]/\delta^2$. No pointwise evenness of $F$ in its first variable is required.

Tile the torus by centered cubes of side $\delta$ around the grid, taking periodic lifts at the boundary. Every point in a cube has distance at most $\delta$ from its center in four dimensions. Its $h$ is within the multiplicative factor $1+2\pi$ of the center value, in both directions. For the centered half-second difference of each site symbol the fourth-axial-derivative Taylor error is at most $C\delta^2 h(q)^{-6}$, uniformly through $|s|\le\delta$. Converting the grid average of this weight to its integral using the cell comparison costs at most $(1+2\pi)^6$.

To compare the grid average of $\tfrac12\partial_s^2F(0,q)$ to its torus integral, a first-derivative bound costs $C\delta\int h^{-5}$. There is a stronger midpoint bound: the linear part of the Taylor expansion around each cell center integrates to zero. The quadratic remainder costs at most $C\delta^2 h(q_{\rm center})^{-6}$ in its cell, using the mixed fourth-derivative estimate and the same weight comparison. In particular the period error and external Taylor error have the same order. For normalized loop measure the sine bound and enlargement to all of $\mathbb R^4$ give exactly the following upper caps:
$$
\int h^{-6}\,\frac{\mathrm d^4q}{(2\pi)^4}\le\frac{\pi^2}{512\mu^2},
\qquad
\int h^{-5}\,\frac{\mathrm d^4q}{(2\pi)^4}\le\frac{\pi^2}{192\mu}.
$$
Indeed $h(q)^2\ge \mu^2+4|q|^2/\pi^2$ on the centered cube. The change of variable $z=2q/\pi$ leaves the factor $1/256$, and the two integrals over $\mathbb R^4$ of $(\mu^2+|z|^2)^{-3}$ and $(\mu^2+|z|^2)^{-5/2}$ are $\pi^2/(2\mu^2)$ and $4\pi^2/(3\mu)$ respectively. Thus
$$
\left|\frac{\operatorname{Re}[B_n(2\pi/n)-B_n(0)]}{(2\pi/n)^2}-\alpha\right|
\le C (L/n)^2 .
$$
The source pure logarithmic remainder is bounded uniformly in $L$. Therefore for $n=L\to\infty$ the finite estimator divided by $\log L$ tends to $-G.\mathrm{slopeConstant}$, equal to $-11/(3\pi^2)$ for the October $SU(2)$ metric.

**Availability of the physical period.** The quadrature argument applies to the chosen actual symbol at any such grid. Identification of its two samples with determinant Hessians requires `Awards` at that side. In `common_hessian_supplier_on_strip` the floor is assumed at every side, and the sworn metric premise is given at each side of the chosen cofinal sequence. A desired sworn side can be prepended to that sequence with every original joint bound retained. In particular the project's cofinal-to-all-side periodization proof gives it for $n=L$ for a fixed summable metric sworn along the cofinal sequence, or the existing all-side result suffices on its constructed beds. One need not identify off-grid symbols from distinct supplier choices. The moment estimate and diagonal conclusion here are mathematical derivations from the explicit physical symbol.
