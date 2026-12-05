# Local topological charge in the original massless measure

Issue #305, adjoint overlap C14/C18. Input main 08c8cc5dd2020acc178aabc9aa1cbc96610d812e. Human operator Li Botao. Derivation by OpenAI Codex. Let $q_K$ be the signed cell integral in the [cubical index theorem](cubical_index_action.md), on $N=32\cdot3^j$ with $\beta/\log N$ fixed positive. Under the original massless thermal vacuum, $\beta q_K$ on a fixed microscopic cell converges in law to
$$
 \frac{v}{4\pi^2}\big(\chi^2_9-\widetilde\chi^2_9\big),
 \qquad
 \lim_{j\to\infty}\beta\,\mathbb E|q_K|=\frac{128v}{35\pi^3}.            \tag{1}
$$
The two chi-squares are independent sums of nine squared real standard Gaussians. With $d_i=e^{ik_i}-1$ for the four lattice axes, the positive constant is
$$
 v=\int_{[-\pi,\pi]^4}
 \cos^2(k_3/2)\cos^2(k_4/2)
 \frac{|d_1|^2+|d_2|^2}{\sum_{i\,\mathrm{axes}}|d_i|^2}
 \frac{d^4k}{(2\pi)^4}.
$$
The same law and mean hold under the complete zero-mass terminal insertion for a uniformly sampled fine cell. The pure gauge law and original vacua with $0\le m\le M/N$, $M$ fixed, also obey (1). In particular the expected sum of **absolute** cell charges has leading coefficient $128v/(35\pi^3)$ in units $N^4/\beta$, even for the vacuum supported on total signed index zero.

## Quadratic part on a fixed patch

Fix a finite cubical patch and a spanning tree of its edge graph. In tree gauge every remaining edge is a loop based at the root. Under a change of root frame all these matrices are conjugated together. The [joint local loop law, equation (1)](running_local_wilson_law.md) applies to their scaled deviations from identity for conjugation-invariant tests. In particular their scaled norms are tight. With probability tending to one the tree-frame edge logs exist in a common smooth chart. Their joint invariant tests have the same limit as those of the scaled deviations, by Taylor's formula. At a uniformly sampled patch the same argument applies to the complete top law.

Let $X_i$ denote the unscaled infinitesimal original edge coordinate along axis $i$, and let $\tau_i$ translate its base one lattice step. The oriented face curl at first order is $(\tau_i-1)X_j-(\tau_j-1)X_i$. To identify the curvature of the smooth interpolation at this order, use on a unit cube parameters $s_i=\xi(u_i)$ from its construction. The linear curvature is the exterior derivative of the one-form with $ds_i$ coefficient given by multilinear interpolation of the eight parallel $i$-edge coordinates in the three other variables. Indeed, on extending one direction $t$ work in its axial frame. At first order its gauge transformation subtracts the gradient of the upper-to-lower frame displacement; transverse face curls are unchanged. Each transverse curvature interpolates linearly between the two endpoint values (the nonaffine errors in (3) of the construction have degree at least two). The longitudinal curvature is its old longitudinal face value times $\xi'(u_t)$, with the sign of the ordered face fixed by the oriented edge curl. Iterating gives for $F_{ij}$ in the $du$ frame the factor $\xi'(u_i)\xi'(u_j)$ times the bilinear interpolation, in the two complementary variables, of its four parallel face curls. Direct differentiation of the displayed one-form prescription gives exactly these components, including the shared-face restrictions. Thus this prescription can be used in one tree frame or in any additive edge gauge. A discrete gradient interpolates to the differential of the multilinear vertex interpolation.

Write $\overline F_{ij}$ for the arithmetic mean of those four oriented *linear* face curls. In the integral of $F_{ij}F_{kl}$ with complementary pairs, every axis carries one $\xi'$ and one interpolation weight, either $\xi$ or $1-\xi$. Both weights integrate against $\xi'$ to $1/2$. Therefore the quadratic part of $q_K$ is
$$
 \frac{1}{4\pi^2}\operatorname{Tr}
 \big(\overline F_{12}\overline F_{34}
      -\overline F_{13}\overline F_{24}
      +\overline F_{14}\overline F_{23}\big).                         \tag{2}
$$
The remainder is bounded on a fixed patch by a constant times the cube of its largest tree-frame edge-log norm. Indeed all slab formulas, their finitely many coordinate derivatives entering the curvature, and their integrals are smooth functions of those finitely many link coordinates near identity, with bounded third derivatives there. The curvature vanishes at identity. Tightness thus makes the remainder times $\beta$ tend to zero in probability. This reasoning gives the simultaneous limit for any fixed finite set of cell charges.

## Gaussian input and absolute moments

One may realize the limiting edge potential as three independent colours of a real stationary Gaussian vector field on the four-dimensional lattice. Its coordinate covariance is diagonal in axes and colours, with scalar Fourier multiplier $1/\sum_i|d_i|^2$, which is integrable in four dimensions. Pairing with the currents of the fixed loops gives exactly the covariance in the local Wilson law. Tree gauge changes the linear potential only by a discrete gradient and preserves its curls. Its colour basis is the fundamental anti-Hermitian Pauli basis of operator norm one, in which $\operatorname{Tr}(XY)=-2 X\cdot Y$.

In one cube reflect any one coordinate about the midplane. The average of an oriented $ij$ curl changes sign exactly when that coordinate belongs to $ij$. The centered Gaussian curl law is invariant under this reflection: its edge-potential covariance is invariant under coordinate permutations, reflection, and the corresponding orientation reversal and base shift of an edge (different axes have zero covariance). For two different orientations, choosing a coordinate in their symmetric difference forces their covariance to vanish. All six averages are jointly Gaussian and hence independent within a colour. Their variances are equal; averaging the $12$ face multiplies the Fourier curl by $(1+e^{ik_3})(1+e^{ik_4})/4$, giving exactly $v$ above. The integrand is positive on a set of positive measure.

Thus (2) for the scaled curls is $v/(2\pi^2)$ times the dot product of two independent nine-component standard normal vectors, absorbing the three pairing signs into the Gaussian entries. Orthogonally passing to their sum and difference divided by $\sqrt2$ gives (1). Conditioning on the first vector, the mean absolute dot product is $\sqrt{2/\pi}$ times its mean Euclidean length, namely
$$
 \sqrt{2/\pi}\,\frac{\sqrt2\,\Gamma(5)}{\Gamma(9/2)}
 =\frac{256}{35\pi}.
$$
Finally $\beta|q_K|\le5\beta E_K/(9\pi^2)$, and the 24 scaled plaquette deficits in this cell are uniformly integrable by the local Wilson law and its first-moment estimate. This proves convergence of the absolute moment under each stated sampling law. The argument applies to any fixed finite sum of these cells as well. The [surface fluctuation calculation](cubical_charge_surface_law.md) uses that joint limit.
