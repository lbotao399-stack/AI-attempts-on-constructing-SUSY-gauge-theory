# A rational enclosure of the Wilson one-loop mass coefficient

OpenAI Codex. In the normalization of Taniguchi's Tables I–II, the [one-loop pole/axial integral](taniguchi_mass.md) satisfies
$$
 \frac{231641348761745299}{4503599627370496}
 \ \le\ 16\pi^2\int_{[-\pi,\pi]^4}
   \left(\frac1{2W}+\frac2D\right)\frac{d^4 k}{(2\pi)^4}
 \ \le\frac{231641348930457943}{4503599627370496}.
 \tag{1}
$$
Outward to nine decimals this is $[51.434711770,51.434711808]$. It rounds to $51.4347$ in (IV.17) and lies within the supersymmetry diagram estimate $51.4345(5)$ in Table II. It lies strictly above $51.4347$, the upper end obtained by interpreting the table's separate axial $51.4346(1)$ as a single quoted-error interval. The original table reports numerical integration errors. The net physical SU(2) mass shift at this perturbative order is minus (1) times $2g^2/(16\pi^2)$. [Taniguchi, (IV.17) and Tables I–II](https://arxiv.org/pdf/hep-lat/9906026)

## Removal of the singularity

By evenness use the positive momentum cube. Partition by the largest absolute momentum, write that coordinate as $\pi x$ and the three others as $\pi xt_i$, with $x,t_i\in[0,1]$. Put $t_0=1$, $c=\pi/2$, $u_i=t_i^2[\sin(cxt_i)/(cxt_i)]^2$ using the continuous value at zero, $G=\sum_{i=0}^3u_i$, $Q=\sum_{0\le i<j\le3}u_i u_j$, and $H=G+(\pi^2/2)x^2Q$. In each coordinate $1-\cos k_i=(\pi^2/2)x^2u_i$. The identity $D=2W+2\sum_{i<j}(1-\cos k_i)(1-\cos k_j)$ then gives $D=\pi^2 x^2H$. The Jacobian supplies $x^3$, four choices of the largest coordinate supply four, and (1) is precisely the ordinary four-cube integral of
$$
                 f=64x(1/G+2/H).                              \tag{2}
$$

## Complex bounds for the quadrature error

Only **one** variable is complex at a time. For $x$ within $r=1/32$ of a real $x_0\in[0,1]$, use $\sin z/z=\int_0^1\cos(yz)dy$. Each real sinc is at least $2/\pi$ and its derivative in $x$ has modulus at most $(\pi/4)\cosh(\pi/64)<4/5$. Thus each sinc changes by relative modulus less than $1/25$. The $u_i$ change by at most $0.082$ times their real values; the pairs $u_i u_j$ change by at most $0.17$ times their real values. A zero $t_i$ remains zero. At the real point $u_i\le1$, $G_0\ge4/\pi^2>2/5$, $Q_0\le(3/2)G_0$. Since $|x^2-x_0^2|\le65/1024$, one obtains
$$
 |H-H_0|\le 0.082G_0+0.17(H_0-G_0)
       +5(65/1024)(1.17)(3/2)G_0
       <0.65 H_0.
$$
Also $|G|\ge0.918G_0$ and $|x|\le33/32$. Thus (2) is analytic and has modulus below $2048$ on this tube.

If one $t_i$ is within $1/8$ of $[0,1]$, the real part of its complex $u_i=[\sin(cxt_i)/(cx)]^2$ is at least $-(1/8)^2\cosh^2(c/8)>-1/60$. The bound extends continuously to $x=0$. The remaining real coordinates include $t_0=1$, so the other terms of $G$ sum to at least $2/5$. In $H$ the real coefficient multiplying the varied $u_i$ is $1+(\pi^2/2)x^2\sum_{j\ne i}u_j\le7$ by the sine formula. Hence $\operatorname{Re}H\ge2/5-7/60$ and $\operatorname{Re}G\ge2/5-1/60$. Again the modulus of (2) is below $2048$.

Use 16 equal panels in $x$ and four in each $t_i$. A Bernstein ellipse of parameter two on a panel of length $h$ stays within $3h/8$ of that panel, as follows by pairing the elliptical angle with the cosine point on the real interval. All these ellipses lie in the proved tubes. The Chebyshev coefficients of a function bounded there by $M=2048$ have modulus at most $2M\,2^{-k}$ at index $k$, by the Laurent coefficient estimate on $|z|=2$. Take the 21-node positive Gauss–Legendre rule on each panel, exact through degree 41. The truncated Chebyshev tail after degree 41 has supremum at most $2M\,2^{-41}$. Both integration and the positive rule have operator norm one under the probability normalization of an interval. Summing panel lengths and telescoping through four coordinates gives total quadrature error at most $16M\,2^{-41}$, already in the units of (1).

## Rational nodes, rounding and replay

The [certificate](certify_ward_mass.py) isolates all 21 simple Legendre roots in disjoint rational intervals of width at most $2^{-100}$. Numerical guesses select the initial rational intervals; rational polynomial signs and bisection prove every enclosure. The weights are enclosed with exact rational interval evaluation of $2/[(1-z^2)P'_{21}(z)^2]$. Rational alternating bounds in Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ enclose $\pi$. The node, weight and $\pi$ endpoints are converted outwards to binary64. For each node pair the degree-26 lower and degree-24 upper Taylor polynomials in $z$ enclose sinc by alternation (the lower includes the negative $z^{26}/27!$ term). Every multiplication, addition, subtraction and division in those precomputed evaluations is rounded outwards. The remaining three indices can be sorted by permutation symmetry with exact multiplicities $1,3,6$.

At each sorted tuple the endpoint expression in (2) uses only positive additions, products and quotients, using upper denominators for the lower evaluation and conversely. For nearest-rounded normal binary64 inputs let $R=(1-2^{-52})^{-1}$. A quantity within $R^{\pm k}$ of its exact evaluation has exponent cost $1+\max(k,l)$ on addition to another positive quantity and $1+k+l$ on multiplication or division. In the code the three-weight product including multiplicity costs 3, the $x$ times its quadrature weight costs at most 2, $G$ costs 3, the pair sum costs at most 5, and its coefficient $(\pi^2/2)x^2$ costs at most 4. The cost of $H$ is at most 11. The weighted sum of the two fractions has total cost below 32. Allowing exponent 64 and the rounding of the final outward enlargement, the factors $1\pm 2^{-42}$ rigorously enclose that calculation. The code checks lower bounds $2^{-20}$ on positive nodes and weights used outside the sinc construction and $2^{-35}$ on its $u_i$; all remaining tuple arithmetic is far inside the normal binary64 exponent range. Each lower term is rounded down and each upper term up onto the integer mesh $2^{-52}$. The per-array signed-integer overflow checks and arbitrary-precision accumulation of those exact integer sums eliminate a floating summation error. Adding the analytic error gives (1).
