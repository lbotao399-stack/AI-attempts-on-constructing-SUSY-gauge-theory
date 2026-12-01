# Exact reflected expectation of the summed magnetic–electric observable

Use the compact plaquette averages, dimensionless factor $N^2/g$, and unit-integral time profile $b$ from [the fixed-physical-separation construction](magnetic_zero_mode.md). For $i=2,3$ take $B_{1i}$ from its oriented magnetic plane, and $E_i$ from $\tfrac12(P_{+0,+i}-P_{-0,+i})$. All four vectors are transported to the same positive-time root with the same spatial profile. Define the gauge-invariant real polynomial

$$
F=(B_{12},E_2)+(B_{13},E_3)
$$

in the Pauli inner product. The electric vectors are odd and the magnetic vectors even under time reflection.

**Uniform spatial weight.** On the ordered limit's reduced matrix $Z$ the two magnetic rows equal $B_{1i}=[Z_1,Z_i]$. The electric rows are $[Z_0,Z_i]$ plus independent, centered Gaussian rows independent of $Z$. With both electric rows written in the positive coordinate orientation, the cross covariance on opposite supports equals minus the unit Pauli metric in each direction, with zero covariance between different spatial directions. This follows from the native Hessian on the temporal axis: the transverse directions are diagonal by independent spatial reflections and have equal diagonal entries by permutations. Section 2 of the companion calculation proves the cross coefficient $-1$ for either time reflection, as well as one-half variance $\sigma^2=\ell\int b(t)^2\,dt-1$.

Let $S$ have spatial rows $Z_1,Z_2,Z_3$, and put $Q=S^TS$ and $K=\operatorname{tr}(Q)\mathbf1-Q$. The reduced law is absolutely continuous, so $S$ is invertible almost surely. Conditional on $S$, the temporal row $z=Z_0$ has centered Gaussian density of precision $K$, multiplied by $1+z^TQ^{-1}z$ and renormalized. For $u=Z_1$ as a color column, the cross product identity gives

$$
\sum_{\substack{i=2,3\\\mathrm{spatial\ planes}}}
([u,Z_i],[z,Z_i])=u^TKz,\qquad
\sum_{\substack{i=2,3\\\mathrm{spatial\ planes}}}|[u,Z_i]|^2=u^TKu .
$$

The $i=1$ terms vanish, so both equalities use precisely the stated $K$. Wick's formula in this tilted Gaussian yields

$$
\mathbb E[(u^TKz)^2\mid S]
=u^TKu+
\frac{2u^TQ^{-1}u}{1+\operatorname{tr}(Q^{-1}K^{-1})}.
$$

Indeed the two cross pairings of $(u^TKz)^2$ with $z^TQ^{-1}z$ contribute $2u^TQ^{-1}u$. The identity $S Q^{-1}S^T=\mathbf1$ gives $u^TQ^{-1}u=1$. The additional term is positive for every invertible $S$.

The determinant lemma also gives its expectation exactly:

$$
\mathbb E\!\left[\left.\frac{\det Q}{\det(Z^TZ)}\right|S\right]
=\frac{1}{1+\operatorname{tr}(Q^{-1}K^{-1})}.
$$

In the conditional integral the factor $1+z^TQ^{-1}z$ cancels. By Cauchy–Binet the four squared row-deletion minors of $Z$ sum to $\det(Z^TZ)$. The positive reduced law is invariant under permutations of all four rows. The expected ratio of each squared minor to that sum, including $\det Q/\det(Z^TZ)$, is therefore $1/4$. The electric reflection contributes an overall minus sign. Its Gaussian cross coefficient $-1$ supplies the term $+u^TKu$, giving exactly

$$
\lim_{\substack{N\to\infty\\6\mid N}}\lim_{g\downarrow0}
\langle(\Theta F)F\rangle_g
=\mathbb E\left[u^TKu-(u^TKz)^2\right]
=-\frac12 .
$$

**Moments and bounded test.** In the reduced matrix law the quartic action $S_{\rm red}=\tfrac12\sum_{\mu<\nu,\,\mathrm{planes}}|[Z_\mu,Z_\nu]|^2$ has Laplace transform $(1+s)^{-9/2}$ for $s>-1$, by the dilation $Z\mapsto(1+s)^{-1/4}Z$. Every commutator therefore has moments of all orders. The six individual squared commutators have equal mean $3/2$, giving $\mathbb E[u^TKu]=3$, $\mathbb E[(u^TKz)^2]=7/2$, and

$$
\mathbb E F^2=\frac72+3\sigma^2=\frac12+3\ell\int b(t)^2\,dt .
$$

At fixed $N$ the compact $F$ is bounded by $C_{N,b}S_g/g^2$ by plaquette coercivity. The partition-function exponential moment ensures uniform integrability through the $g\downarrow0$ limit of its reflected product. In the subsequent $N$ limit the three quantities involved are the fixed reduced matrix law, the convergent one-half Gaussian variance, and the convergent cross covariance; independence and the finite moments above apply directly.

For a single fixed bounded continuous function use $T_R(F)=\max(-R,\min(F,R))$. An explicit radius is available. Conditional on $Z$, the Gaussian contribution to $F$ has variance $\sigma^2 u^TKu\le2\sigma^2S_{\rm red}$ and $|u^TKz|\le2S_{\rm red}$. Thus

$$
\mathbb E F^4\le128\,\frac{9\cdot11\cdot13\cdot15}{16}
+96\sigma^4\frac{9\cdot11}{4}.
$$

The change in the reflected expectation is bounded by $2\sqrt{\mathbb EF^2\,\mathbb EF^4}/R$. Taking $R$ greater than eight times the square root with the displayed fourth-moment bound puts the uniform-weight reflected expectation below $-1/4$. Its support has fixed positive physical distance from both time planes.

At a fixed period $N$, let $C_N(b)$ denote the raw cross covariance of one Gaussian electric component from §2 of the companion proof, before the odd reflection sign. Then the unclipped, spatially uniform observable obeys

$$
\lim_{g\downarrow0}\langle(\Theta F)F\rangle_g=-\frac72-3C_N(b).
$$

In that proof the periodic multiplier has value one at zero and its continuum-circle Fourier coefficients at integer displacement $j$ are bounded by $Ce^{-\kappa |j|}$. The nonnegative cell weights have sum one and all reflected separations lie at least $N/5$ sites from their nearest periodic image for sufficiently large $N$. Summing the two geometric image tails therefore gives, for either reflection,

$$
\left|\lim_{g\downarrow0}\langle(\Theta F)F\rangle_g+\frac12\right|
\le \frac{6 C N e^{-\kappa N/5}}{1-e^{-\kappa N}} .
$$

Finally choose a smooth unit-integral spatial weight supported in one contractible box as in §4 of the companion proof. The same four-vector transfer and curvature-multiplier estimate apply separately to the two electric planes. As these weights tend in $L^2$ to the uniform spatial weight, the bounded reflected expectations converge to the strictly negative one just obtained. One fixed such spatial weight and the same finite $R$ work for both reflections. The value $-1/2$ above belongs to the *unclipped, spatially uniform* observable in the ordered limits on the compact periodic-spin torus.
