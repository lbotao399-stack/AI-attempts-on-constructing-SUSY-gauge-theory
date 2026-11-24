# The iterated short-path coefficient differs strictly from the soft-mass subtraction

Write $c_\infty=\lim_{N\to\infty}\lim_{g\downarrow0}m_{*,N}(g)/g^2$ for the [unpinned two-hop definition](thermal_mass_coefficient_volume_limit.md). For the common one-loop axial and supersymmetry subtraction $m_{\rm pole}^{(1)}$ of the nearest-neighbor Wilson regulator, one has the strict separation

$$
  \boxed{\displaystyle \frac{m_{\rm pole}^{(1)}}{g^2}\le-\frac9{20}
        <-\frac13<c_\infty<-\frac1{40}.}                         \tag{1}
$$
The first bound follows from the [Wilson on-shell calculation](taniguchi_mass.md). The two limits in the short-path coefficient appear in the indicated order.

## Scalar convolution of the original link derivatives

Integrals in each torus variable have normalized measure $dk/(2\pi)^4$. Write $a_i=\sin k_i$, $b_i=\sin l_i$, $d_i=a_i-b_i$, $s_i=\sin((k_i+l_i)/2)$ and $u_i=\cos((k_i+l_i)/2)$. The inverse scalar gauge denominator is $1/\Delta(l-k)$ with $\Delta(k)=2W(k)$. Use $W,D$ of the [fixed-volume coefficient](unpinned_mass_coefficient.md). Let $B=\int |a|^2/D(k)$ and define $T$ by $c_\infty=-2T/B$. The [original-link derivative](unpinned_mass_coefficient_review.md) gives

$$
 T=\int\frac{dk\,dl}{(2\pi)^8}\frac{1}{\Delta(l-k)D(k)D(l)}
  \sum_{i\ne j\ {\rm ordered\ axes}}d_j
  \big[u_i s_i(a_i b_j-b_i a_j)+u_i^2(W(l)a_j-W(k)b_j)\big].       \tag{2}
$$
Indeed the gauge vertex in direction $i$ is $s_i+i u_i\gamma_i$. The curvature derivative is $-u_i[\gamma\cdot d,\gamma_i]/2$. In the spin trace the two real terms with a Wilson scalar have respective factors $W(k)(d_i b_i-d\cdot b)$ and $W(l)(d\cdot a-d_i a_i)$. The term with the scalar gauge vertex has factor $(d\cdot b)a_i-(d\cdot a)b_i$. This gives (2). Comparing at each $k,l$ with the curvature form uses the same resolvent derivative: its spin-scalar and spin-vector parts vanish against the curvature insertion. Thus both expressions may be multiplied by the same scalar functions of $k,l$ before integration.

For each ordered $i,j$, symmetry under $k\leftrightarrow l$ reduces the numerator under the integral to

$$
 2u_i s_i a_i (a_j b_j-b_j^2)+2u_i^2 W(l)(a_j^2-a_j b_j).
$$
Here $2u_i s_i=a_i\cos l_i+b_i\cos k_i$ and $2u_i^2=1+\cos k_i\cos l_i-a_i b_i$. Every term now factors into a trigonometric polynomial in each of $k,l$. The twelve ordered pairs give equal integrals in infinite volume. At finite volume temporal antiperiodicity splits the pairs into three types with multiplicities $3,3,6$. The [finite discrete convolution](short_mass_convolution.py) checks its normalization against the exact rational $3^4$ result.

## Exact finite Laurent-polynomial integration

For $0\le X\le L$, take $\cos\theta=1-2X/L$ and the cubic power of the normalized Fejér kernel

$$
 F_{R,L}(X)=\left[\frac{R+2\sum_{j=1}^{R-1}(R-j)\cos(j\theta)}{R^2}\right]^3,
 \qquad P_{R,L}(X)=\frac{1-F_{R,L}(X)}{X}.
$$
The geometric sum of the first $R$ phases gives $0\le F_{R,L}(X)\le\min(1,(L/(R^2X))^3)$. Since $F(0)=1$, $P$ is a polynomial. Take $(R,L)=(16,64)$ for $D$, $(8,16)$ for $\Delta$, so both have $L/R^2=1/4$. The upper bound $D\le64$ follows from $D=2W+2\sum_{i<j}(1-\cos k_i)(1-\cos k_j)$, monotone in the four individual $1-\cos k_i$. Replace each inverse in (2) and $B$ with the corresponding $P$, obtaining $\widetilde T,\widetilde B$. Also set $\widetilde J=\int P_{16,64}(D)$. The [exact integer replay](certify_iterated_mass_distinction.py) gives

$$
 \lfloor10^{10}\widetilde B\rfloor=1510846010,\quad
 \lfloor10^{10}\widetilde T\rfloor=135116485,\quad
 \lfloor10^{10}\widetilde J\rfloor=839762001.                     \tag{3}
$$
In detail, the Laurent coefficients of $2D$ are $40$ at zero, $-8$ on an adjacent axis site and $1$ on each signed diagonal of a coordinate plane. Those of $\Delta$ are $8$ at zero and $-1$ at adjacent sites. Integer-scaled Horner recurrence with these kernels computes the coefficients of both polynomials. Sign and permutation invariance reduces each index to its ordered absolute coordinates. Only $|x|_1\le20$ occurs in the gauge polynomial of degree 20. For a separated term $f(k)h(l)$ of (2), exact integration is the sum over those $x$ of the gauge coefficient at $x$ times the $fP(D)$ coefficient at $x$ and the $hP(D)$ coefficient at $-x$. Up to five extra axis shifts in the scalar coefficients suffice. At recurrence step $t$ of total degree $n$, each computed coefficient has origin reach $2t$ and distance at most $2(n-t)$ from the requested output support for the $2D$ kernel. The verifier explicitly enforces both bounds and preserves integer arithmetic through final rational division.

## Uniform analytic error

The curvature form of the unfiltered numerator integrand in $T$ is bounded at each pair $k,l$ by

$$
                \frac{\sqrt{45}}{D(k)\sqrt{D(l)}}.                 \tag{4}
$$
To see this use a random plane vector with covariance the rank-three curl projector at $q=l-k$. The spin trace inner product is $\operatorname{tr}_4(U^\dagger V)/4$. For the plane combination of the bivector vertex $U$ in (3) of the fixed-volume note, the mean squared spin norm is at most $3$ since the six Clifford bivectors are orthonormal and $|u_i|\le1$. For the vector vertex $E$, contraction of an antisymmetric plane tensor with $s$ has operator norm at most $|s|$, followed by coordinatewise multiplication by $u_i$. Its mean squared norm is at most $3|s|^2\le12$. Only the terms $W(l)UU$ and $U(\gamma\cdot b)E$ contribute. Cauchy–Schwarz with $\|\gamma\cdot b\|=|b|$ gives $3W(l)+6|b|\le\sqrt{45}\sqrt{D(l)}$, proving (4).

For $X=D$ or $\Delta$ put $J_\alpha(X)=\int X^{-\alpha}$ and $I_\alpha(X)=\int F_{R,L}(X)X^{-\alpha}$. On the cube where each $|k_i|\le\pi/2$, $X\ge\Delta\ge(8/\pi^2)|k|^2$ by the chord bound for sine. Off this cube, $X\ge2$. Integrating the radial majorant on all of $\mathbb R^4$ for the first part and using $F\le1/512$ for the second gives, for $0\le\alpha<2$,

$$
 I_\alpha(X)\le \frac{\pi^2}{512}\left(\frac14\right)^{2-\alpha}
    \left(\frac1{4-2\alpha}+\frac1{2+2\alpha}\right)
      +\frac{J_\alpha(X)}{512}.                                  \tag{5}
$$
Since $J_1(D)=\widetilde J+I_1(D)$, (3) and (5) imply $J_1(D)<0.088$ and $J_{1/2}(D)\le\sqrt{J_1(D)}<0.297$. The inner cube lies in $|k|\le\pi$, so the same radial integration without a filter gives

$$
 J_{3/2}(D)\le\frac{(\pi^2/8)^{3/2}\pi}{8\pi^2}+\frac{J_1(D)}{\sqrt2}<0.118.
$$
Equation (5) gives $I_1(D)<0.0039$, $I_{1/2}(D)<0.0023$, $I_0(D),I_0(\Delta)<0.0029$. All these decimal bounds are terminating rationals and follow already with $\pi<22/7$.

The product of the three factors $1-F$ lies between zero and one, with deficit at most their three individual deficits summed. For the gauge deficit, at fixed $q$, Hölder exponents $3/2,3$ give $\int D(k)^{-1}D(k+q)^{-1/2}\le J_{3/2}(D)$. The two other deficits factor by independence of $k,l$. Thus

$$
 |T-\widetilde T|\le\sqrt{45}\,[I_1(D)J_{1/2}(D)+I_{1/2}(D)J_1(D)
                                   +I_0(\Delta)J_{3/2}(D)]<0.01146.
$$
Also $\widetilde B\le B\le\widetilde B+I_0(D)$ since $|a|^2/D\le1$. Substitution of the rational enclosures into $-2T/B$ proves (1). The discrepancy excludes identifying this short-path zero with the soft-mass condition by taking the ordered limits alone. It does not exchange weak coupling with physical refinement.
