# The two elementary collision terms of the Wilson supercurrent

Use the thermal Wilson–Majorana measure at $g_N^2=K/\log N$ for fixed $K>0$, with $m_N\to0$ and $-d_0(4/g_N^2)/2\le m_N\le1/2592$. Use the distances, field normalizations, common rooted color frame and diverging range $R_N\le L_N\le\sqrt N$ of the [short-distance theorem](uv_supercurrent_limit.md). The current in this note is its full point-split $S_\mu$, with the clover divided by $g_N$. At a fine site the current and its backward divergence have rescalings $R_N^{7/2}$ and $R_N^{9/2}$, respectively. A lattice sum against a smooth test carries $R_N^{-4}$ per site. The physical torus period $\ell$ is fixed, so $\ell R_N/N\to0$.

Write $\Pi_{ij,kl}(x-y)$ for the real one-color Maxwell covariance of the oriented faces $ij$ and $kl$ in the limiting Euclidean frame. Here $i,j,k,l,\mu$ label frame directions $0,1,2,3$, and $i<j$, $k<l$ label positive planes. Write $D_W^{-1}(x-z)$ with the subscript “lim” below for the limiting free covariance of $\lambda(x)$ against $\bar\lambda(z)$, whose Fourier multiplier is $-\mathrm i\gamma^\mu p_\mu/|p|^2$. We use the source's Euclidean metric for these frame contractions. Fix the same unit color component for $F_{kl}(y)$ and $\bar\lambda(z)$. The limiting distribution of the rescaled divergence with these two insertions, ordered as $S,F,\bar\lambda$, is
$$
 \begin{aligned}
 &\big[(\gamma_l\partial_k-\gamma_k\partial_l)\delta(x-y)\big]
              (D_W^{-1})_{\rm lim}(x-z)\\
 &\hspace{9mm}-
    \sum_{\substack{0\le i<j\le3\\\mathrm{positive\ planes}}}
       \gamma_i\gamma_j\,\Pi_{ij,kl}(x-y)\,\delta(x-z).
 \end{aligned}                                                     \tag{1}
$$
Each derivative in the bracket acts on its delta distribution in the $x-y$ variable. For arbitrary source colors multiply (1) by their original color inner product. For an unbarred last field multiply on the right by the original $C^{-1}$. Both distributions act on the whole space of the three independent insertion positions, including the triple diagonal.

**Divergence.** Before differentiation the Wick contraction is
$$
 -\sum_{\substack{0\le i<j\le3\\\mathrm{positive\ planes}}}
   \gamma_i\gamma_j\gamma_\mu\,
        \Pi_{ij,kl}(x-y)\,(D_W^{-1})_{\rm lim}(x-z).
$$
In the independent difference coordinates $x-y,x-z$, the two factors form an ordinary tensor product of distributions. Differentiation at fixed $y,z$ acts on both factors. In the first derivative the antisymmetric three-gamma term contracts with the Bianchi identity, which holds at coincidence since exterior multiplication twice by the Fourier momentum is zero. The other two Clifford terms have sum $+\gamma^j\partial^i\Pi_{ij,kl}$, with the full oriented antisymmetric extension in $i,j$. Contracting the curvature multiplier $(p\wedge)(p\wedge)^*/|p|^2$ on its first slot gives
$$
 \partial^i\Pi_{ij,kl}
      =(\delta_{jl}\partial_k-\delta_{jk}\partial_l)\delta .
$$
The second differentiated factor obeys $\gamma^\mu\partial_\mu(D_W^{-1})_{\rm lim}=\delta I$ by Clifford multiplication. This gives the minus sign and the full positive-plane sum in (1).

**Passage through coincidence.** First take the large lattice limit at fixed integer $R$. For each finite set of sites, including coincident sites, the [original joint tensors](joint_microscopic_gluino_curvature.md) give the Maxwell covariance and Wilson Pfaffian in the source's ordering. The two species in the current have zero mutual contraction. On taking $R\to\infty$ the elementary pair from a current to an external field has multipliers $\Pi(p/R)$ and $R^{-1}D_W(p/R,0)^{-1}$, respectively, on the rescaled Brillouin zone. Their norms are bounded there by $1$ and $C/|p|$. A clover average or an endpoint shift contributes bounded phases tending to one. A rescaled difference on the product is bounded in Fourier space by $|p|+|q|$ for the two incoming momenta $p,q$. These majorants, against Schwartz tests, are integrable in four dimensions for each momentum separately.

For a general smooth compactly supported test of all positions one may integrate in the momentum of each contracted pair. In a Wick term the current has one curvature partner and one fermion partner, at distinct **source slots** even when their coordinate values coincide. Its two difference variables and the differences for every remaining elementary pair are independent coordinates. In terms of the edge momenta, each momentum enters an elementary endpoint of its own, so the Fourier transform of the joint test decays to every order in all edge momenta. On the lattice the sampled transform is its periodization. Choosing the edge momenta in the centered zone, the elementary endpoint components give the same rapid-decay bound uniformly in $R$: the distance of that endpoint frequency to the reciprocal lattice is its centered length. Summing the images of a Schwartz transform with a sufficiently larger decay exponent preserves this bound. The current momentum can be reduced modulo the zone without affecting the estimate. This proves distributional convergence by dominated convergence, also for the difference. The [common diagonal](uv_supercurrent_limit.md) bounds the finite-volume error in each site-coordinate moment by $e^{-L_N^2}$ over the required box. The lattice sums, source dimensions and the single difference cost only a fixed power of $L_N$ on each fixed compact support.

For one current and any fixed collection of elementary sources, apply (1) to each choice of its curvature and fermion partners, multiply by the remaining elementary contractions and keep the Pfaffian ordering sign. The same independent-coordinate proof works term by term. Coincidence here means distributional testing in the original independent positions. Products defined by restricting external positions to a diagonal require their own local extension. The interacting Ward contacts at fixed physical length on a critical trajectory remain open.
