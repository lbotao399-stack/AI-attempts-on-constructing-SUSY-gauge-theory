# A resolution test for long measured paths

Which part of the decay of a measured Wilson line is due to the block kernel alone? There is an exact crossover for any fixed compact connected Lie group with faithful link representation. We prove it at the level of the conditional laws. Its application to the pure interacting schedule uses [the link marginals](simple_positive.md#7-link-marginals-have-analytic-densities-and-full-support). The argument applies also to the gauge-only part of the corresponding auxiliary measurement on other models, with the qualification about signed integrals in section 4.

## 1. Statement

Let $G$ be connected of dimension $d>0$, $L$ a faithful unitary representation of dimension $l$, $s(V)=1-\operatorname{Re}\operatorname{tr}_L(V)/l$ and
$$
  p_\lambda(V)=e^{-\lambda s(V)}/Z_\lambda,\qquad
  Z_\lambda=\int_G e^{-\lambda s(V)}\,dV,\quad \lambda\ge0
$$
with Haar probability. This is the block noise, **without** the admissibility bump of the microscopic action. Use the metric $(X,Y)_0=-\operatorname{tr}_L(XY)/l$, the nonpositive Laplacian $\Delta$ of this metric and irreducible Casimir eigenvalues $C_\pi\ge0$ of $-\Delta$. At fixed finer fields and predictor choices $Q_b$, write $U_b=V_b Q_b$ for the distinct measured positive links. The $V_b$ are independent with this density.

Let a finite set of oriented link words have, for each word $j$, a set of $k_j$ distinct **private** underlying bonds. Each private bond occurs exactly once in that word, in either orientation, and nowhere in the other words. Unselected portions can intersect and repeat arbitrarily, even inside a word. Condition on the predictors, all finer data and all the unselected links of this measurement step. For $k_j>0$ the conditional joint density of the words $W_j$ is exactly
$$
        \prod_j p_\lambda^{*k_j}(W_j Y_j^{-1}),                    \tag{1}
$$
where $Y_j$ is the product in the same order with just the private links replaced by their predictors. Indeed the inverse of a private link gives $Q_b^{-1} V_b^{-1}$, and $p_\lambda$ is inversion invariant. Move the noises to the left by conjugating them with the accumulated deterministic prefixes. Conditional independence and centrality leave their product laws unchanged. Conditioning here never includes a coarser observation that depends on these unintegrated draws.

There are constants $c,C>0$ depending only on $G,L$ such that for $k\ge1$
$$
        \|p_\lambda^{*k}\,dg-dg\|_{\rm TV}
                       \le C e^{-c k/(1+\lambda)} .                 \tag{2}
$$
We use total variation distance $\sup_E|\mu(E)-\nu(E)|$ for probabilities. The bound is uniform in the deterministic product. If $\lambda\to\infty$ the scale in (2) is optimal:

* $k/\lambda\to0$ gives convergence in law to the identity for the noise product.
* $k/\lambda\to t\in(0,\infty)$ gives convergence in total variation to the heat law of $e^{t\Delta/2}$ at the identity.
* $k/\lambda\to\infty$ gives convergence in total variation to Haar.

In particular the conditional prediction in the middle case is convolved with a **nonconstant** heat kernel. In the last case (1) can be replaced by independent Haar products with total variation cost at most the sum of (2). The unselected data retain their original joint law. Equal words are kept equal, not resampled. For two words with no such representation as separate private products there is no general conclusion from (1).

## 2. Uniform estimates on the group

Write $T=1+\lambda$. Near identity $s(\exp X)=|X|_0^2/2+O(|X|_0^4)$, the Haar Jacobian is a positive constant times $1+O(|X|_0^2)$, and both are even. The complement of any identity neighborhood has a positive minimum of $s$ by faithfulness. Consequently
$$
   Z_\lambda\asymp T^{-d/2},\qquad
   p_\lambda\ge c T^{d/2}\quad\text{on }|X|_0\le c_1/\sqrt T ,
   \qquad \int|\nabla s|^2 p_\lambda\,dg\le C/T.                    \tag{3}
$$
Use a chart containing this ball and take $c_1$ small. The estimates follow by polar integration of the upper and lower Gaussian bounds, with $|\nabla s|\le C|X|_0$ on the chart. The constants also cover $0\le\lambda\le1$ by compactness.

Let $c_\pi$ be the multiplier (14) of [the positive-form proof](simple_positive.md#8-what-the-measured-law-determines). It belongs to $[0,1]$. More generally for any finite-dimensional unitary irrep the integral of its matrix against this density is $c_\pi 1_{d_\pi}$. For nontrivial $\pi$ we claim
$$
     c_\pi \le C_0 T/C_\pi^{\rm eig},\qquad
     1-c_\pi\ge c_0\min(1,C_\pi^{\rm eig}/T),\qquad
                   C_\pi^{\rm eig}=C_\pi .                          \tag{4}
$$
The superscript distinguishes the eigenvalue from constants in a bound. The first inequality follows by integrating the Laplacian against the normalized character. Indeed
$\|\Delta p_\lambda\|_1\le\lambda\|\Delta s\|_\infty+
\lambda^2\int|\nabla s|^2 p_\lambda\le C_0 T$.
For $C_\pi\ge 2C_0T$ this gives a gap of at least $1/2$.

For all other $\pi$ choose a ball $|X|_0\le b/\sqrt T$ as in (3) so small that $\|d\pi(X)\|_{\rm op}\le1$ there. This choice is uniform since
$\sum_i\|d\pi(E_i)v\|^2=C_\pi\|v\|^2$ for an orthonormal basis $E_i$ of $\mathfrak g$. On this ball $1-\operatorname{Re}\operatorname{tr}\pi(\exp X)/d_\pi$ is at least $c\,\operatorname{tr}(d\pi(X)^*d\pi(X))/d_\pi$ by the real cosine bound. Integrate the latter with the lower density from (3) in the chart. The Euclidean ball has vanishing mixed second moments and equal diagonal moments. This gives $1-c_\pi\ge c C_\pi/T$, proving (4).

By Peter–Weyl and Plancherel the squared $L^2$ distance is
$$
            \sum_{\pi\ne1} d_\pi^2 c_\pi^{2k}.                    \tag{5}
$$
The eigenvalues in this sum have a strictly positive minimum by connectedness. We use only the compact-manifold trace facts $\sum d_\pi^2 e^{-a C_\pi}<\infty$ for every $a>0$ and $\sum_{\pi\ne1}d_\pi^2 C_\pi^{-b}<\infty$ for $b>d/2$. For instance they follow from the Weyl upper count $O((1+E)^{d/2})$ with multiplicities for a compact smooth Riemannian manifold. Here the Peter–Weyl matrix entries supply exactly $d_\pi^2$ basis vectors per irrep and the Casimir gives their eigenvalue.

For $k\ge T$ the part with $C_\pi\le 2 C_0 T$ is bounded by $\sum_{\pi\ne1}d_\pi^2 e^{-c k C_\pi/T}\le C e^{-c' k/T}$, using half the exponent in the heat trace. For the remaining part take an integer $b>d/2$ and $k\ge b$. Reserve $b$ powers for the first bound in (4), bounding all others by $1/2$. The contribution is at most $C T^b 2^{-2k+b}\le C' e^{-c k}$. This proves (2) by $L^1$–$L^2$ comparison. For $k<T$ or $k<b$ use the trivial distance at most one with a larger constant. The same estimates apply to any fixed product in (1) by telescoping along the probability measures.

## 3. Diffusive regime and sharpness

For each **fixed** irrep use exponential coordinates in (3). In the smaller chart the normalized second moment is $\delta_{ij}/\lambda+O(\lambda^{-2})$, and fourth absolute moments are $O(\lambda^{-2})$. Indeed replacing $e^{-\lambda s(\exp X)}$ by $e^{-\lambda |X|^2/2}$ costs at most $C\lambda |X|^4 e^{-c\lambda |X|^2}$ in absolute value by the integral form of the difference. Include the Haar Jacobian error and normalize. Outside that chart all integrals of bounded functions are exponentially small. The odd terms vanish. Expanding the representation matrix now gives
$$
          c_\pi(\lambda)=1-\frac{C_\pi}{2\lambda}
                                     +O_\pi(\lambda^{-2}).          \tag{6}
$$
Hence for $k/\lambda\to t$ finite the matrix expectations tend to $e^{-t C_\pi/2}1_{d_\pi}$. These determine the weak limit by uniform density of representative functions. For $t>0$, (5) also gives strong $L^2$ convergence to the heat kernel. In the low range the sum is dominated by a summable heat trace since eventually $k/T\ge t/2$. In the high range the estimate $C T^b 2^{-2k+b}$ tends to zero. The heat kernel has summable square coefficients, so splitting the difference in the same two ranges proves the assertion. For finite $t$, testing against a nontrivial normalized character gives an asymptotic absolute difference from Haar of $e^{-t C_\pi/2}$, hence a lower bound of half that size in total variation. At $t=0$ the weak limit is singular against Haar, and in fact the distance tends to one by using arbitrarily small open identity balls.

## 4. Use and limitations in the interacting construction

At a held resolution $s$ use $\lambda_s=\kappa_s\beta_{s+1}$ in this statement. The $s+1\to s$ operation is the conditional one of [Local convergence](simple_positive.md#6-strong-local-convergence-through-the-period-limit). The vacuum marginal at finer arguments stays a probability by the nonnegative adjoint weight. All the **conditional** error bounds therefore apply to the joint vacuum measurement with any bounded Borel functions of the unselected data. For normalized signed insertions measurable before these noise draws one must multiply the bound by their variation in vacuum units. For observables with additional dependence on the private draws, for instance via a centered transfer row, the formula cannot just be used with the same insertion held fixed.

For the increasing schedule include $\kappa_s$ in the finite lists of constants for delay in [Flow](simple_flow.md). At fixed group $\kappa_s=H_s^{o(1)}$ as an upper bound for $H_s=a_0/a_s$, and $\beta_{s+1}=O(1+x_{s+1})=H_s^{o(1)}$ uniformly in the depth beyond that step. This follows also from the trial disks and $x_{s+1}=x+B_g\log H_{s+1}$. Thus a measured loop with a positive macroscopic length in unrepeated private bonds has $k_s\ge c H_s$ and its **conditional** law tends to Haar with error at most $C\exp(-c' H_s^{1-\epsilon})$ for every fixed $\epsilon>0$ and sufficiently large $s$. The same is true jointly for a finite list with such private portions. Conversely at a fixed level, attenuation on an unrepeated word is known exactly from (14) of the positive-form proof and is invertible for fixed representations. This explains why a bare decay on these auxiliary links alone cannot diagnose a physical string tension.

This result is specific to measured links with the independent noise (12). It supplies no Haar replacement at the microscopic top without such a step. For a different estimate on actual fine-link rays with shared portions and insertion derivatives see [Shared paths](shared_paths.md), which has separate hypotheses.
