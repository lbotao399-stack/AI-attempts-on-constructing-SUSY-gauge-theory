# Three tests of the hypotheses

These probability models test what follows logically from the specified symmetries, moments and estimates. They have no interacting gauge history. Throughout, charge two on the tested label acts by a common sign flip. The deterministic extracted scalar may be taken identically zero, so that the terminal logarithm equals the full logarithm. In each of the three examples below the table can be independent of the cutoff index.

## The second moment alone

Let $Z$ take the two values $3\pm\sqrt6$, with probability $(\sqrt6-2)/(2\sqrt6)$ on the larger value, and set $V=\sigma\sqrt Z$ for an independent fair sign $\sigma$. Use the same $V$ at every site. The word moments are the moments of bounded sector values. The global mean is zero, the sign symmetry is exact, and $\mathbb E V^2=1$. Since $Z^2=6Z-3$,
$$
 \mathbb E V^4=3,\qquad \mathbb E V^6=15.
$$
Hence both connected coefficients vanish, $3-3=0$ and $15-15\cdot3+30=0$. All fixed placements have these values already. The missing fact is $V^2=1$ almost surely. In particular the two-point mean and sign symmetry alone cannot replace the square input in [the window proof](WINDOWS.md).

## A bounded sign sum can lose all its mass at infinity

At period $M$ let a common random scalar $Y$ on all cells be $0$ with probability $q_M$, and each of $\pm1$ with probability $(1-q_M)/2$. Take $q_M\to0$. The law is invariant under every translation, lattice reflection and signed permutation of axes. Its reflected form is positive since the configuration is constant. Every nonempty even moment equals $1-q_M$, and odd moments vanish. In the limit there are exactly two deterministic signs, each with square one.

The spectator $1+Y_*$ is even nonnegative in this example and has expectation one. It gives $Y=1$ with probability $1-q_M$ and $Y=0$ with probability $q_M$. Every nonempty selected sublist moment equals $1-q_M$. For each $k\ge2$ the selected connected coefficient at every placement is
$$
 \kappa_k^+(q_M)
 =\left.\frac{d^k}{dt^k}\log\big(q_M+(1-q_M)e^t\big)\right|_{t=0}
 =(-1)^k q_M+O_k(q_M^2).
$$
Indeed the logarithm is $t+\log(1+q_M(e^{-t}-1))$. This also computes the mixed coefficient with distinct labeled sources by substituting their sum for $t$. Consequently, writing $D=3(k-1)$,
$$
 \sum_{x\in X_M}|K_I^+(x)|=M^D q_M(1+O_k(q_M)).
$$
For a fixed tested order choose $q_M=M^{-D}$. The sum tends to one and is uniformly bounded. Every fixed finite window carries vanishing mass, so the complement has limiting mass one. The case $q_M=M^{-D/2}$ even diverges. Both choices satisfy exchange with every fixed summable weight. This gives a sharp boundary for a worst-case **uniform moment error** criterion. At $k=5$ the selected fifth derivative can be nonzero at finite regulators despite exact global odd cancellation.

## Arbitrarily slow growth in the period

Here is a family with translation invariance, signed axis permutations, reflection positivity in every coordinate, common fixed-list limits, and arbitrarily slow divergence of the **unselected** rooted absolute sum. This rules out extracting a period rate from those properties alone.

Let $M$ be even, $L=L_M\to\infty$, $L=o(M)$, and $r=e^{-1/L}$. On the four-dimensional cell torus take a centered real Gaussian field $G$ of covariance
$$
 C(x-y)=\prod_{\nu=1}^4 c_M(x_\nu-y_\nu),\qquad
 c_M(j)=\frac{r^j+r^{M-j}}{1+r^M},\quad 0\le j<M .
$$
Use $Y_x=\operatorname{sgn}G_x$. The discrete Fourier eigenvalues of the one-dimensional covariance are
$$
 \frac{1-r^M}{1+r^M}\,
 \frac{1-r^2}{1-2r\cos(2\pi h/M)+r^2}>0 .
$$
This follows by summing the two finite geometric series. Products give strict positive definiteness on the torus, with variance one. The sign field has all the stated spatial symmetries, bounded moments and exact cancellation of odd moments.

**Reflection.** Split one axis into halves, numbering the first $j=0,\ldots,M/2-1$, and reflect by $j\mapsto-1-j$. The covariance between the first half and the reflected copy is the tensor product of the transverse covariance with the matrix
$$
 \frac{r^{j+k+1}+r^{M-1-j-k}}{1+r^M}.
$$
The latter is a sum of two positive rank-one matrices. Write $B$ for the cross covariance and $A$ for the within-half covariance. Then $B\ge0$ and $A-B\ge0$ by the variance of the difference of the halves. The two halves in reflected order have the law of $Z+X,Z+X'$ for independent centered Gaussians of covariances $B,A-B,A-B$, respectively. The reflected expectation of any bounded function against itself is the mean squared modulus of its conditional mean given $Z$. This proves the same positivity for the sign field.

**Local limit and lower bound.** With $d_\nu$ the shortest coordinate distance, $c_M(d_\nu)\ge e^{-d_\nu/L}$. For fixed separations the Gaussian correlations tend to one. More quantitatively a pair of signs differs with probability $\arccos(C(x-y))/\pi$, by projecting an isotropic Gaussian in the plane on two unit directions with that angle and counting the angular wedges. For even sublists the deviation from one is bounded by twice the sum of the mismatch probabilities to the root, since the product is one if all signs equal the root sign. This works also for sublists omitting the root. For $k$ distinct fixed time cells and $\max_b\|x_b\|_\infty\le aL$, every root-to-follower correlation is at least $\exp(-3a-O_k(1/L))$ for fixed time offsets. Choose $a>0$ small enough and then $L$ large enough that the moment error is at most $1/10$. Equation (5) of [the window proof](WINDOWS.md) gives a lower bound $c_k L^D$ on the rooted absolute sum for $k=4,6$. At every fixed placement the limiting table is exactly the fair mixture of two constant signs. The two limiting components are deterministic, so each clusters.

**Upper bound.** Write $R=\max_b\|x_b\|_\infty$, using periodic distances. If $R>0$, join labels whose spatial distance in this metric is strictly below $R/(k-1)$. The graph is disconnected, since a simple path from the root to a farthest label would have at most $k-1$ edges. Split off one component. Every cross correlation is at most $\eta=2\exp(-R/((k-1)L))$ since all other coordinate factors are at most one.

For $\eta\le1/2$, interpolate the Gaussian covariance between independent blocks and the original one by multiplying the cross entries by $u\in[0,1]$. Every submatrix is positive definite along the segment, by distinct time cells and convexity. For any sublist the derivative of its sign moment has modulus at most
$$
 \sum_{\substack{a,b\ \mathrm{across\ the\ split}\\\text{in the sublist}}}
 \frac{4|C_{ab}|}{2\pi\sqrt{1-u^2 C_{ab}^2}}\ \le C_k\eta ,
$$
counting each crossing once. To see this, differentiating the normal density along the segment gives $\sum_{a,b\ {\rm across}} C_{ab}\partial_a\partial_b$ applied to that density. The identity follows by differentiating its Fourier transform $\exp(-t^\top C(u)t/2)$, with the two symmetric entries canceling the factor $1/2$. For each finite list the least eigenvalue has a positive minimum along the segment, justifying differentiation and integration. Integrate over the two signs by splitting at zero. Each integration contributes a factor of two and fixes one argument to zero. Bound the remaining sign product by one and use the bivariate density there. The estimate needs no uniform inverse covariance.

At $u=0$ the two blocks are independent, so the mixed cumulant is zero by factorization of the source polynomial. The sublist estimates and the finite partition formula, with all moments bounded by one, give $|K_I(x)|\le C'_k\eta$. For larger $\eta$ the same estimate with a larger constant follows from the trivial partition bound, including $R=0$. There are at most $C_D(1+R)^{D-1}$ placements at radius $R$. Summing the exponential bound, or grouping radii in successive intervals of length $\lceil L\rceil$, gives
$$
 c_k L_M^D\ \le\ \sum_{x\in X_M}|K_I(x)|\ \le\ C_k L_M^D
 \qquad(k=4,6)
$$
for large $M$. For any proposed diverging lower rate $b(M)$, one may take $L_M=\min(\sqrt M,b(M)^{1/(2D)})$ to make the sum $o(b(M))$. This is consistent with the sharp growth in a **fixed box** before that box is enlarged. It shows why a rate on the growing physical torus requires quantitative information beyond the common fixed-test limits.
