# Bounds on the unmodified chiral ratio as the cutoff changes

We estimate the **specific numerator and denominator** of [Original chiral limit (3)](sqcd_pole.md), including the reduced complementary determinant. This gives a subextensive bound on the logarithm of the ratio, common Wilson-energy large deviations and a local total variation comparison in either of the two positive gauge laws. There is no estimate here of an order-one or polynomially renormalized continuum value of the ratio.

## 1. Statement

Keep $SU(N_c)$ with $f\le N_c-2$ defining pairs, $d=N_c-f$, $H=SU(d)$ and $j\ge1$ fixed. In this note $N$ is the **mesh side** of the unit four-torus, $a=1/N$, $V=N^4$. Use the four AP cuts and the restricted pricing representation $L$, collar and normalizations of [Pressure (1)](simple_pressure.md) on $H$. Thus $\mu_\beta$ includes the plaquette factors divided by their values at identity, $\beta=2\dim(L)/g^2$ and $\beta/\log N$ stays in a compact subset of $(0,\infty)$. The color basis for this comparison is the pricing basis of Pressure. The spin insertion still uses the original canonical gluino and the fixed profiles of Original chiral limit. Define
$$
 \begin{split}
       p_j&=B_{H,j}T_j,\qquad p_{\rm vac}=p_{\mathfrak h}T_0^{\rm vac},
            \qquad Z_i=\int p_i\,d\mu_\beta,\\
       Z_{\rm g}&=\int d\mu_\beta,\qquad
       p_* = p_{\mathfrak h}(1)\det(1-D_{\mathfrak m}(1)).
 \end{split}
$$
All these integrals are positive for sufficiently fine mesh. Take $\varepsilon_\beta=\beta^{-1/9}(\log\beta)^{8/9}$. For $i=j,\mathrm{vac}$ one has
$$
     \boxed{\displaystyle
     \left|\log\frac{Z_i}{p_* Z_{\rm g}}\right|\le C V\varepsilon_\beta ,
        \qquad
       \left|\log\!\left[
             (y^2/2)^{fj}\lim_{t\downarrow0}
                             \langle\mathcal O_j\rangle_{G,t}\right]\right|
                                 \le 2C V\varepsilon_\beta .}        \tag{1}
$$
In particular taking $y=g/\sqrt2$ or multiplying each test by a fixed power of $N$ leaves the zero limiting log per site unchanged. The two normalized positive measures $p_i\,d\mu_\beta/Z_i$ obey (2)–(3) of Pressure for the Wilson energy, with $\alpha=3(d^2-1)/2$ in the rate function. They also obey the **average over translates** in [Microscopic (3)](simple_microscopic.md) for every patch side $b$ with $b^{43}(\log\beta)^8/\beta\to0$. For translation-invariant profiles this holds on each translate. Thus fixed-size microscopic curvature measurements, in those units, cannot in general resolve the chiral sectors with high confidence at a typical translate. These are measures of the residual expression after the soft limit.

## 2. Spectral estimates for the complementary block

Use [Pressure sections 2–6](simple_pressure.md#2-a-common-product-of-gaussian-integrals). There are three modifications to check. First, on the shell $E\le A V\log\beta/\beta$, the normalized Hilbert–Schmidt displacement estimate (11) of Pressure for ordered singular values applies also to $D'=1-D_{\mathfrak m}$. Indeed the sign displacement is the same, and the restricted representation of $H$ on $\mathfrak m$ is fixed. The free spectrum now has fifteen zeros of its symbol, with linear growth at each. Its actual AP gap is still at least $c/N$, and its count below $t$ is bounded by $CV(t+1/N)^4$, by the same ball count with fifteen centers. In particular its inverse-square sum is bounded by $CV$ and $|\log p_*|\le CV$.

Second, for the lower comparison use the sample of [Complement section 4](complement_kernel.md#4-separation-of-scales-and-exact-nullity) including its modulation $\delta_{\rm m}=a^{3/2}$ in the numerator. In the vacuum use the identity links. At the modulated sample the ordered positive singular values of $D'$ have
$$
                 \sum_{\sigma_\ell>0}\sigma_\ell^{-2}\le CV .       \tag{2}
$$
For detail, at the unmodulated smooth seed the estimate (3) of Complement controls the Laplacian of the two-step shifts on its low-singular subspace by $C(t^2+a^2)$. The heat trace bound of Pressure section 5 applies to this Laplacian on each parity subgrid of side $N/2$, since each two-step shift is a unitary transport and the scalar comparison walk is periodic there. Thus the count of singular values below $t$, **including all near-zero copies**, is bounded by $CV(t+a)^4$. Apart from the fixed $15j$ modes per complex fundamental or dual copy and no exceptional modes for the AP fixed summands, the singular values are at least $ca$ by Complement section 2. Perturbation of norm $O(a^{3/2})$ preserves half this gap away from those copies and the count bound with a new constant. Integrating the count from $ca/2$ bounds the inverse squares on that part by $CV$.

On the finite-dimensional part the Schur complement in Complement (8) has exactly $j$ zeros per defining or dual copy, and every other singular value at least $c a^{3/2}$. To pass this lower bound to the original matrix use the block Gaussian elimination into the Schur complement and $QD'Q$. Both triangular matrices and their inverses have norm at most $1+O(a^{1/2})$ since the off-diagonal entries are $O(a^{3/2})$ and the high inverse has norm $O(1/a)$. The min–max inequalities for multiplication by invertible matrices give the claimed lower bound on every positive singular value. These finitely many terms cost $O(a^{-3})$, within (2). The unbroken adjoint block retains its original $ca$ gap above its forced zeros, its compressed profiles bounded below and its own inverse-square estimate by the same small displacement. At the vacuum these are just the free estimates.

The nonzero value of $T_j$ is the product of the positive singular values of $D'$ with power **one**, deleting $2fj$ zeros. Use the concavity estimate (12) of Pressure with this power and (2) for the reverse inequality at the seed. The free deletion costs $O(\log N)$, as there. The usual adjoint term has power one half. Thus on the shell and at the respective seeds,
$$
          p_i(U)\le p_*e^{CV\varepsilon_\beta},\qquad
          p_i(U^0)\ge p_*e^{-CV\varepsilon_\beta} .                \tag{3}
$$
Outside the shell $T_j,T_0^{\rm vac}\le1$, so the same large-$A$ tail comparison holds. In applying the lower-box estimate of Pressure section 4 use internal seed displacement $O(LN^{-3/2})$ in place of $O(LN^{-2})$, by the actual plaquette displacement. This remains smaller than every fixed inverse power of $\beta$. The crossing faces have the analogous bound. No tree at the exact modulated seed has to agree with a tree selected at a neighboring link sample.

## 3. The analytic comparison

The square-root formulation in Original chiral limit is convenient on the real slice. For the ray estimate use a polynomial with **no square root**. On the index-$j$ part let $r=2fj$. There
$$
             T_j=[u^r]\det(1-D_{\mathfrak m}+u D_{\mathfrak m}).
                                                                    \tag{4}
$$
In fact $D_{\mathfrak m}$ is normal. Every eigenvalue other than zero and one is paired with its complex conjugate by $\Gamma$. A one demands a power of $u$ and a zero contributes one. Thus if there are exactly $r$ ones, the coefficient is the product of the remaining absolute values of $1-\lambda$, with no sign. More than $r$ ones give zero. For the vacuum use $r=0$ everywhere.

On $|z|\le4$ in [Pressure section 6](simple_pressure.md) the Wilson sign continuation applies to both $D_{\mathfrak h}$ and $D_{\mathfrak m}$. The real rays from the seed stay in its sector. Formula (4) continues the required weight on them, including points at which extra kernel vectors appear. Expand by column choices. Each choice contains $r$ columns from $D_{\mathfrak m}(z)$ with norms bounded by $1+C\delta$, where $\delta$ is the link radius in that estimate. The volume of the parallelepiped on the remaining columns is bounded by the product of the largest $\dim D_{\mathfrak m}-r$ singular values of $1-D_{\mathfrak m}(z)$, by the exterior operator norm. Writing $\sigma_\ell^0$ in **increasing** order at the seed gives
$$
 \left|[u^r]\det(1-D_{\mathfrak m}(z)+uD_{\mathfrak m}(z))\right|
   \le (CV)^r(1+C\delta)^r\prod_{\ell>r}(\sigma_\ell^0+C\delta).
$$
Divide by the positive value at the seed and use (2) and Cauchy–Schwarz. The log of the quotient of moduli is at most $C(\log V+V\delta)$. Multiplication by the adjoint continuation therefore preserves Pressure (14). The original functions on the real segments are nonnegative, so the Jensen and Harnack bounds (15), ray rescaling and lower integral apply without losses beyond $O(V\varepsilon_\beta)$. This proves (1) and the tilted estimates and hence the energy conclusions.

Finally, in [Microscopic section 4](simple_microscopic.md) change the lower-seed error there to $O(L N^{-3/2})$. It is still negligible for every allowed $b$. The analytic and spectral comparisons just proved, with the same $L$ as in that section, give its lower comparison and upper bound on the shell with $e_b$ in place of $\varepsilon_\beta$. These are the only inputs about the nongauge coefficients to its argument with the box variables. This proves the stated local comparison. In particular the global sector constraint survives while the test is confined to the indicated small boxes.

[Finite checks](check_sqcd_pressure.py) test (4) on complex rays and real slice degeneracies and the exterior-volume estimate. They do not test the probability estimates in growing boxes.
