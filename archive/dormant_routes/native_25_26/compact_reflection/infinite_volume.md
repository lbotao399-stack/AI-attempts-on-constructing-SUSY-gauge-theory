# Infinite-volume curvature hierarchy in the ordered limit

Use zero flux, both angles zero, and the periodic four-corner compact measure. Fix finitely many real smooth compactly supported two-form tests on $\mathbb R^4$ with arbitrary spacetime and spatial means. Embed their supports into the centered physical four-torus of side $\ell$ once they fit. For reflected tests take the positive supports strictly in $t>0$, with a common positive distance from the time plane, and embed them into $0<t<\ell/2$ together with their reflected copies. On each half choose a common root and paths in a fixed box containing its supports. Take $g\downarrow0$ at fixed $N$, then $a=\ell/N\downarrow0$ at fixed $\ell$, then $\ell\to\infty$.

## Removing the constant matrix contribution

For an oriented curvature plane $\mu\nu$, its compact numerator is the transported skew plaquette, scaled by $1/(ga^2)$ and smeared by integrated cell weights. After the first two limits each insertion is the sum of the Gaussian curl on the torus and its constant contribution

$$
\ell^{-2}\sum_{\substack{\mu<\nu\\\mathrm{coordinate\ planes}}}
 (Z_\mu\times Z_\nu)\int_{\mathbb R^4}f^{\mu\nu}(y)\,\mathrm d^4y .
$$

Here $f^{\mu\nu}$ is the metric dual of the given test in the Cartesian frame and the cross product is the Pauli bracket. The covariance and the two limits follow from the central-chart convergence and the integrated-cell Fourier proof for smooth tests, retaining every nonzero four-momentum including those of spatial momentum zero. The contribution above follows by summing the spatially constant commutators exactly. The three-color Gaussian curl is independent of the real $4$ by $3$ matrix $Z=NX$ of rescaled constant logarithms. [Fixed-size chart law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee02bad01a3fa28f358ae58857c7c99c3b5/n1/weak_coupling_measure.md) · [Finite four-corner comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee02bad01a3fa28f358ae58857c7c99c3b5/n1/twisted_small_volume.md)

The probability density of $Z$ is a normalized multiple of $\det(Z^TZ)e^{-S}$ with $S=\frac12\sum_{\mu<\nu,\ \mathrm{coordinate\ planes}}|Z_\mu\times Z_\nu|^2$. In the integral with $e^{-uS}$, $u>0$, dilation by $u^{-1/4}$ gives $u^{-18/4}$ from the twelve coordinates and degree-six determinant. Differentiation gives $\mathbb E S=9/2$. Row permutation symmetry then gives

$$
\mathbb E\,|\ell^{-2}Z_\mu\times Z_\nu|^2
=\frac{3}{2\ell^4}\qquad(\mu\ne\nu).
$$

The mean-square norm of the displayed constant contribution is at most $3/(2\ell^4)$ times the square of the sum of the absolute component integrals. Thus it vanishes for every fixed test. The same dilation gives $\mathbb E e^{vS}=(1-v)^{-9/2}$ for $v<1$, so the contribution also tends to zero in every finite moment. These estimates concern fixed physical supports during the last limit. A normalized spatial average whose support grows across the torus is a different source family.

## The continuum covariance

For momentum $K$, the Fourier test is $\widehat f(K)=\int e^{-\mathrm iK\cdot y}f(y)\,\mathrm d^4y$. For $K\ne0$, write $\Pi(K)=(\mathrm iK\wedge)(\mathrm iK\wedge)^\dagger/|K|^2$, using the Euclidean one- and two-form metrics. It is the orthogonal projection onto curvatures of the form $K\wedge v$. The one-color torus covariance is

$$
\ell^{-4}\!\sum_{\substack{K\in(2\pi/\ell)\mathbb Z^4,\ K\ne0\\\mathrm{Fourier\ modes}}}
\langle\widehat f(K),\Pi(K)\widehat h(K)\rangle
\ \longrightarrow\
\int_{\mathbb R^4}\frac{\mathrm d^4K}{(2\pi)^4}
\langle\widehat f(K),\Pi(K)\widehat h(K)\rangle .
$$

The Fourier transforms are the same on every sufficiently large torus since the original supports embed. The summand is continuous off zero, bounded there by the product of Schwartz Fourier bounds, and has at most one discontinuity if extended by zero at $K=0$. Riemann sums on bounded momentum boxes converge. For $\ell$ large the mesh is at most one; on every mesh cube the value of $(1+|K|)^{-s}$ at its vertex is bounded by a constant times its value anywhere in the cube. Its tail integral tends to zero if $s>4$, uniformly for these meshes. This proves the full-space limit including the low-momentum region without a restriction on the test's mean. The original temporal frequency zero at spatial momentum different from zero and the nonconstant temporal modes at zero spatial momentum were both included. Joint Gaussian convergence and the vanishing matrix term yield convergence for every bounded continuous conjugation-invariant cylinder, including jointly reflected ones. All fixed polynomial moments converge as well. At the first step global plaquette coercivity bounds each tested curvature at fixed lattice by a constant times $\sqrt{S_g}/g$, and $Z_0(\sqrt2g)/Z_0(g)$ bounds the exponential moment of $S_g/(2g^2)$ as $g\downarrow0$. At the next steps the Gaussian moment formula and the displayed matrix exponential moment bound apply.

## Reflection and the free observable algebra

The limiting curvature covariance pairs the scalar vector-potential Green function with the conserved current $J^\nu=-\partial_\mu f^{\mu\nu}$. For spatial Fourier momentum $\mathbf p\ne0$ put $\omega=|\mathbf p|$ and let $\mathbf I=\int_0^\infty e^{-\omega t}\mathbf J(t,\mathbf p)\,\mathrm dt$, where $\mathbf J$ denotes the spatial components of the unnormalized spatial Fourier transform. The reflected temporal scalar kernel is $e^{-\omega(t+s)}/(2\omega)$. Time reflection reverses the time component, and $\partial_t J^0+\mathrm i\mathbf p\cdot\mathbf J=0$ gives $\mathbf p\cdot\mathbf I=\mathrm i\omega\int_0^\infty e^{-\omega t}J^0(t,\mathbf p)\,\mathrm dt$. The one-color reflected form is therefore

$$
\int_{\mathbb R^3}\frac{\mathrm d^3\mathbf p}{(2\pi)^3\,2|\mathbf p|}
\left|\mathbf I-\mathbf p\,\frac{\mathbf p\cdot\mathbf I}{|\mathbf p|^2}\right|^2
\ge0 .
$$

The integrand before the measure factor is bounded near $\mathbf p=0$, and the Fourier transforms decay rapidly at infinity. The omitted single spatial point has measure zero. The Gaussian exponential Gram identity followed by density of exponentials in finite-dimensional Gaussian $L^2$ gives reflection positivity for bounded cylinders of all colors. This applies in particular to the invariant cylinders inherited from compact gauge-invariant observables.

These are the Euclidean covariances of three free Maxwell field strengths, with the three-dimensional real color rotation action of $\mathrm{Ad}\,SU(2)=SO(3)$. The associated free observable theory is the $SO(3)$-invariant part of the Maxwell vacuum theory. Its local algebras may be represented as the fixed algebras of the three free field strengths in double cones on the invariant vacuum Hilbert subspace. Inclusion, spacelike commutation, Poincaré covariance and the positive translation spectrum are inherited from the free Maxwell vacuum representation: derivatives of the massless Pauli–Jordan commutator have light-cone support, its one-particle states have the forward light-cone spectrum and two transverse polarizations, and the internal color rotations commute with spacetime transformations. Vacuum cyclicity in the invariant subspace follows by averaging local free-vacuum approximants over the compact color group. This identification is confined to the free curvature observables of the ordered limit. Interacting SYM reconstruction and its supercharges remain open.
