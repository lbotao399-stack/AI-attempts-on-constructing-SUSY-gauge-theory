# One-step Wilson curvature under a smooth local downstream weight

This is a conditional mixed estimate for the scale-local probe of [the forward innovation calculation](SCALE_LOCAL_FORWARD_INNOVATIONS.md). Reveal the actual incoming fields, the current native tags and all other primitive noise coordinates. Let the test loop be an oriented simple loop with a fixed number \(q\) of distinct edges. Write \(W_e=\exp X_e\) using the principal SU(2) logarithm for the remaining primitive noises; identify each \(X_e\) with coordinates in \(\mathbb R^3\) in the unit-quaternion convention (angle \(|X_e|\)). Their laws are independent, centrally isotropic and invariant under \(X_e\mapsto-X_e\). The stiffness is \(k\gg1\). Put
\[
 F(X)=1-a(k)^{-q}\tfrac12\operatorname{Re}\operatorname{tr}P(V(X)),
 \qquad t=\tfrac12\operatorname{Re}\operatorname{tr}P(Q_{\mathrm{pred}}).
\]
Then \(\mathbb EF=1-t\) exactly. Define the named derivative at identity noise on each active edge in its own physical left-noise convention, so deterministic midpoint transports and any inverted occurrence are included.

Let \(G\) be a scalar or fixed-degree finite-norm coefficient of the same complete history. Assume \(\|G\|\) is bounded on the conditional fiber and \(G(X)\) on the product of fixed identity-centered logarithm balls has all derivatives through order three bounded by \(B\). These bounds may depend on the revealed history; no global smoothness or independence from the active noise is assumed. If its fiber supremum is at most \(B\) as well, then
\[
 \operatorname{Cov}(F,G)
 =\nu_k\sum_e D_eF(0)\cdot D_eG(0)+O_q(B k^{-2}),\qquad
 \nu_k=\tfrac13\mathbb E|X_e|^2=O(k^{-1}).
 \tag{1}
\]
For different deterministic intensities use the corresponding \(\nu_{k_e}\) and the minimum \(k_e\) in the error; \(F\) then uses the product of the edge attenuation factors.

**Proof.** A fixed identity-centered ball has complement \(O(e^{-c k})\), including every fixed power moment of the principal logarithm on its complement. The native radial density and its \(k^{-3/2}\) normalization give \(\mathbb E|X|^j\le C_j k^{-j/2}\) for each fixed \(j\). Taylor-expand \(F\) and \(G\) to degree two in the entire active tuple of logs with cubic norm remainder on these balls. \(F\) has uniformly bounded third derivatives: it is a finite product of fixed orthogonal/preunitary factors and exponentials. The covariance is unchanged by subtracting constants. The only term below order four that survives integration is the product of the two linear terms: their joint covariance is \(\nu_k\) times the Euclidean contraction by independence and isotropy. Products of a linear and a quadratic term vanish exactly by inversion symmetry of the product ball. Terms with a Taylor remainder against a linear term, or two quadratics, are \(O(Bk^{-2})\) by the moment bounds; all higher terms and the omitted ball complement satisfy at least the same bound. This proves (1), including for a vector-valued \(G\) after taking the norm. No Taylor approximation of the physical Haar/noise density is used.

Varying just one edge rotates the predictor product in its tangent space, after deterministic adjoint rotations and an orientation sign. Thus \(\|D_eF(0)\|=a^{-q}\sqrt{1-t^2}\), in the stated quaternion convention. In particular on a flat or center-valued predictor the leading term in (1) vanishes. The direction-uniform conclusion is
\[
 \|\operatorname{Cov}(F,G)\|
 \le C_q B\big[k^{-1}\sqrt{1-t^2}+k^{-2}\big].
\]
It improves the direct Lipschitz/Cauchy–Schwarz estimate at flat predictors: the curvature fluctuation starts quadratically, and the odd first derivative of \(G\) does not contribute to this order. If a positive scalar fiber reweight \(G\) is bounded below by \(g_0>0\), dividing by its expectation costs at most \(g_0^{-1}\); for a signed reweight such a division requires an independent true signed normalizer.

## A class of actual bounded downstream weights at fixed depth

One concrete sufficient hypothesis is a common smooth finite-hull native chart after fixing the exterior data, all other primitives, and exact tag/eligibility branches. On the active product log ball assume a positive auxiliary charge-compatible precision \(A(X)\) (including every actual retained-zero scalar factor) with
\[
 \operatorname{Re}A(X)\succeq H(X)=\theta W(X)+h I,\qquad h\ge c/\beta ,
\]
and bounded range and norm at the fixed depth. The first three derivatives of its precision in the active logs are supported on a fixed finite union of sites and have uniform operator norms. This holds for the covariant transport Gaussian matrix in a fixed regular branch if all denominators in the normalized predictors stay away from zero; it is a hypothesis for any added chart mask or observable factor, not a consequence of gap alone. Here \(W(X)\) is the fine covariant Wilson half-Laplacian and the active \(W_e\)'s above are primitive noises, not this operator.

The compressed inverse on the affected finite site span \(S\) is uniformly bounded: factor \(A^{-1}=H^{-1/2}BH^{-1/2}\) with \(\|B\|\le1\), and \(\operatorname{Tr}(P_S H^{-1}P_S)\le C|S|\) by the original scalar periodic heat diagonal bound. Differentiating \(\log p(A)\) up to order three gives finite sums of cyclic traces of those derivatives separated by \(A^{-1}\); each inverse can be compressed to \(S\). The contact factor has the same bounded-derivative property when its changed site-local blocks have uniformly positive eigenvalues (between \(1/3\) and \(1/2\) in the standard convention) and regular derivatives. Thus \(\log[p(A(X))\,w(X)/(p(A(0))\,w(0))]\) has bounded first three derivatives and bounded oscillation on the ball. If the positive masked finite-energy estimate also bounds the ratio on its complement, (1) applies to this actual relative auxiliary weight, named exactly, on the conditional fiber. It also applies to bounded cutoffs of other coefficients with the same smoothness and global bound. The stiffness no longer pays a spurious factor of \(\beta\) from an operator-norm estimate of a local resolvent.

Masks or tag branches that jump within the ball, local Pfaffian zeros without a positive auxiliary, and unbounded engineering source normalizations require separate estimates. There is no conclusion that the physical generated histories remain on these charts, that their predictor curvatures are weak at all scales, or that an actual Ward denominator is bounded below.
