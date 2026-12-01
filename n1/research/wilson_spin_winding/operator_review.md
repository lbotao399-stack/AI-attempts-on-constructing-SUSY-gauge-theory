# Open Wilson half-cylinders and the spin normalization

OpenAI Codex, independent derivation. Consider one of the flips $Z_s\to Z_{s+1}$ in [the Wilson current proof, §§7–8](../wilson_temporal_clover_sources/README.md). Here $1\le s\le3$ counts the already antiperiodic axes, $j$ is one of the remaining periodic axes, $V=N^4$, and $|m|\le1/2592$. Write $T=K^{1/2}vF_{\rm can}K^{1/2}$ for the positive Wilson transfer with $j$ as time, on the physical gauge–Fock space. Its spatial slice contains the inherited antiperiodic spin seam. The normalized trace with antiperiodic $j$ has partition $Z_{s+1}=\operatorname{Tr}T^N$; restoring periodic $j$ inserts fermion parity $\Pi$, so $Z_s=\operatorname{Tr}(\Pi T^N)>0$. Positivity of $Z_s$ follows independently by taking an existing antiperiodic axis as time. Common positive scalar prefactors in these transfer formulas cancel in every ratio below.

## 1. Exact positive occupation-sector interpolation

Let $P_r$ project onto occupation $r$ of the $6N^3$ coherent gluino modes of a $j$-slice. The physical Gauss projection commutes with $P_r$. The fugacity insertion $\Gamma(aI)=\sum_{r\,\mathrm{occupations}}a^rP_r$ replaces the coherent overlap across one transition by the overlap with its two Grassmann arguments contracted with $aI$. This scales the original forward and reverse projected hoppings on that cut by $a$. At $a=0$ only the vacuum sector crosses. This follows by expanding the coherent overlap in exterior powers. The scalar gauge convolution $K$ commutes with all $P_r$; hence the cut kernel is $K^{1/2}\Gamma(aI)K^{1/2}$. This places the fugacity exactly between two copies of the chosen kinetic-centered $T$. Moving it through $F_{\rm can}$ would change the answer since the spatial Majorana pairing can change occupation by two. The full transfer does commute with $\Pi$.

Take even $N=2h$ and put $H=T^h$. With two diametrically separated cuts, the coefficient multiplying $a^r b^l$ in $\operatorname{Tr}(\Gamma(aI)H\Gamma(bI)H)$ is

$$
c_{rl}=\operatorname{Tr}(P_r H P_l H)=\|P_l H P_r\|_{\rm HS}^2\ge0,
\qquad c_{rl}=0\ \text{when }r-l\text{ is odd}.
$$

Here $\|\cdot\|_{\rm HS}$ is the Hilbert–Schmidt norm on the full physical space, including the gauge links. The positive and negative fugacity corners are the ordinary and parity traces. Specifically the physical interpolation $Z(a,b')$ of §8, whose equal signs have periodic $j$, equals the expression above at $(-a,b')$. The minus can be put at either cut by the support $r=l\bmod 2$.

Along equal positive fugacity $t$ define the even and odd sector sums $E(t)$ and $O(t)$ by summing $c_{rl}t^{r+l}$ with $r,l$ both even or both odd respectively. Both sums are positive at $t>0$. In particular $c_{00},c_{11}>0$. The invariant occupation-zero space contains the Fock vacuum and the invariant occupation-one space contains a gluino contracted with the color curvature of a spatial plaquette. Both are nonzero. The physical transfer is injective and positive since all kinetic representation multipliers are strictly positive and the finite-slice multiplication is positive and invertible. Thus both diagonal compressions of $H$ are nonzero. Under either positive sector weight let $\mu_{\rm even}(t)$ or $\mu_{\rm odd}(t)$ denote the mean of $r+l$. Then

$$
\begin{aligned}
\log\frac{E(1)}{O(1)}
&=\log\frac{c_{00}}{c_{11}}
 +\int_0^1\frac{\mu_{\rm even}(t)-\mu_{\rm odd}(t)+2}{t}\,dt,\\
\frac{Z_{s+1}}{Z_s}
&=\coth\!\left(\frac12\log\frac{E(1)}{O(1)}\right).
\end{aligned}
$$

Indeed $t\partial_t\log E=\mu_{\rm even}$ and $t\partial_t\log O=\mu_{\rm odd}$. The constant two removes the leading power $O(t)/(c_{11}t^2)\to1$, while $E(t)\to c_{00}$; the integrand is bounded by a fixed-volume constant times $t$ near zero. The endpoint gap $\log(E(1)/O(1))$ is strictly positive. A lower bound $c e^{-CN}$ for this gap gives $Z_{s+1}/Z_s\le1+2c^{-1}e^{CN}$, sufficient for (14). The integral uses two positive sector ensembles and their one-point occupation means. Every scalar normalization common to the two sectors cancels. The odd open coefficient $c_{11}$ is a positive half-cylinder matrix norm measured with one occupation at each cut. Control of the positive endpoint difference to exponential accuracy is still a dynamical condition.

For every period, a single actual cut gives the same formula with $c_r=\operatorname{Tr}(P_rT^N)\ge0$, sums $\sum c_rt^r$ in the two sectors, the observable $r$, the coefficient ratio $c_0/c_1$, and the additive constant one in place of two. For odd $N$, the symmetric formal choice $H=T^{N/2}$ also reproduces the physical endpoints but has fractional half lengths in its intermediate interpolation. Actual unequal integer half lengths need not give positive joint coefficients from positivity of $T$ alone. For instance take three even occupations $0,2,4$ and the positive matrix with diagonal $(2,2,2)$ and off-diagonal entries $T_{12}=-1/10$, $T_{13}=T_{23}=1$, made symmetric. Its leading principal minors are $2,399/100,189/50$. With lengths one and two, the coefficient for the first two occupations is $T_{12}(T^2)_{21}=-3/50$. This matrix tests only that inference from positive transfer.

The one-cut fugacity polynomial also gives an exact count of the parity-sensitive Lee–Yang zeros. Let $f(a)=\sum_{r\,\mathrm{occupations}}c_ra^r$ and count its complex roots $\zeta$ with multiplicity. Both $f(1)=Z_{s+1}$ and $f(-1)=Z_s$ are strictly positive. Factoring $f$ gives

$$
\log(Z_{s+1}/Z_s)=\int_0^\infty
\left[\#\{\zeta:|\zeta+1|\le r\}-\#\{\zeta:|\zeta-1|\le r\}\right]\frac{dr}{r}.
$$

For each root the integral equals $\log(|\zeta-1|/|\zeta+1|)$. The cutoff polynomial has finitely many roots and neither endpoint is a root. Every pair $\zeta,-\zeta$ cancels identically, so all roots of an even factor cancel irrespective of their number or closeness to the unit circle. An $O(N)$ bound on the positive part of this integrated count for each flip suffices for the separated-current estimate.

There is an unconditional zero-free tube about the real interpolation. At real $a\in[-1,1]$ quantize in the original time with a fixed antiperiodic sign, so the cut is spatial and the thermal partition $f(a)$ is positive. Moving its strength by complex $z$ adds $z$ times the sum of $N^3$ seam bilinears to the action, up to an immaterial common sign. The bilinear on one bond has coefficient $C(1-\gamma_j)/2$ tensored with an orthogonal adjoint transporter: the two oriented terms of the Majorana action combine by skew transposition. This is a sum of six products of unit-norm site rows. At equal physical times insert the whole polynomial in the joint Berezin map; at distinct times use physical Schatten Hölder. Equations (8) and (11) of [the canonical source bound](../stage35_20261124/sources/physical_resolution_transfer_bound.md) give $6^d(18145/81)^d$ for a normalized ordered product of $d$ seam bilinears. The contraction of the color indices of each complete bilinear preserves the physical space; expand into color rows only for its one-slice operator norm. This also works in the interpolated background because all spatial shifts have norm at most one. Expanding the original Berezin exponential therefore proves

$$
\left|\frac{f(a+z)}{f(a)}-1\right|
\le \exp[6(18145/81)N^3|z|]-1.
$$

Every zero has distance at least $\log(3/2)/[6(18145/81)N^3]$ from the real segment. In particular a root with negative real part contributes at most $\log(1+2/\operatorname{dist}(\zeta,-1))\le 3\log N+C$ to the physical log ratio. Roots with nonnegative real part contribute nonpositively. After canceling opposite pairs with multiplicities, it therefore suffices to have at most $C N/\log N$ remaining roots with negative real part. This is a sufficient count on the actual single-cut polynomial, still unproved near the interacting critical mass.

## 2. A quartic spectral regulator for independent comparison

Use the full Wilson matrix $D$ at a given spin, an operator norm bound $H_0=8+1/2592$, and the positive full-mode weight $W=\det((D^\dagger D)^2+z^4I)^{1/8}$ for $0<z\le H_0$. This choice gives the following pointwise cost relative to the original oriented Pfaffian $P$, with each singular value $\sigma$ counted with its multiplicity:

$$
\log(W/|P|)=\tfrac18\sum_{\sigma\,\mathrm{singular\ values}}
                       \log(1+(z/\sigma)^4).
$$

At a zero interpret this cost as positive infinity. The normalized Wilson measure multiplied by $W$ is a probability at the original spin. Let $\mathbb E_W$ denote that law. Its expectation of the displayed cost equals, by Tonelli,

$$
\tfrac12\int_0^\infty
  \mathbb E_W\#\{\sigma\le x\}\frac{z^4}{x(x^4+z^4)}\,dx.
$$

For each single-axis spin flip, the traces of polynomials in $D^\dagger D$ of degree below $N$ are identical. Each surviving single factor displaces a path by at most one along that axis: the two projected forward hops have orthogonal spin projectors, as do the reverse ones. Thus degrees below $N$ have zero winding. To quantify the comparison, set $t=z/H_0$ and use $\log(x^2+z^4)=2\operatorname{Re}\log(x+iz^2)$ on $0\le x\le H_0^2$. In the Chebyshev expansion after mapping this interval to $[-1,1]$, the absolute coefficient of degree $d\ge1$ in $\log(x+iz^2)$ is at most $2|q|^d/d$, with $q=e^{-\alpha}$ and $\cosh\alpha=1+2it^2$, $\operatorname{Re}\alpha>0$. This follows by factoring $x+iz^2$ as a constant times $1+2q\cos\theta+q^2$. Moreover

$$
\cosh(\operatorname{Re}\alpha)=\sqrt{1+t^4}+t^2\ge1+t^2,
\qquad \operatorname{Re}\alpha\ge2\operatorname{arsinh}(t/\sqrt2)\ge t.
$$

The last inequality follows by differentiation on $[0,1]$. Trace dimension $12V$, the factor $1/4$ for the real logarithm and the two spins give

$$
|\log(W_{s+1}/W_s)|\le
        \frac{12V e^{-Nt}}{N(1-e^{-t})}.
$$

Taking $t=5\log N/N$ for sufficiently large $N$ bounds this error. Jensen at the original spin gives $Z_W/Z_{\rm abs,1}\le\exp(\mathbb E_W\log(W/|P_1|))$. Thus the physical log ratio for three flips is bounded by the original log average-sign loss $\log(Z_{\rm abs,1}/Z_1)$, this expected cost and three times the winding error. If $\mathbb E_W\#\{\sigma\le H_0x\}\le A V x^d+B(Nx)^\gamma$ for $0<x\le1$, with $3<d<4$ and $0<\gamma<4$, split the integral at $x=t$ and $x=1$ in dimensionless units. The cost is at most $C[A V t^d+B(Nt)^\gamma+Vt^4]$, hence is $o(N)$ along the prescribed sequence. The additive low-mode term allows a different density law near zero. This calculation only needs spectral input at the original spin.

## 3. Independent check of the exact common polynomial weight

For an odd integer $n$ and an integer $k\ge2$ put $q(x)=[\sin(n\arcsin x)/(nx)]^{2k}$, taking $q(0)=1$, and $p(x)=-\int_x^1(1-q(t))\,dt/t$. The quotient before its $2k$th power is an even polynomial of degree $n-1$ by the multiple-angle formula. Hence $p$ is an even polynomial of degree at most $2k(n-1)$ and $p(x)-\log x=\int_x^1q(t)\,dt/t\ge0$. The geometric-series identity for $\sin(n\theta)/\sin\theta$ gives $q(t)\le\min(1,(nt)^{-2k})$ for $0<t\le1$.

The positive majorant of $|P|$ is

$$
W=H_0^{6V}\exp\!\left[\tfrac12\sum_{\sigma\,\mathrm{singular\ values}}
                                     p(\sigma/H_0)\right].
$$

The coefficient $1/2$ counts all $12V$ singular values: $|P|^2=|\det D|$. The polynomial trace is in $D^\dagger D$ of degree at most $k(n-1)$. If $k(n-1)<N$, the weight is identical on the same links at every real spin structure by the path argument above. Its excess log weight at the original spin is exactly $(1/2)\int_0^1q(t)\#\{\sigma\le H_0t\}\,dt/t$. Thus

$$
\log(Z_4/Z_1)\le \log(Z_{\rm abs,1}/Z_1)
+\tfrac12\int_0^1q(t)\mathbb E_W\#\{\sigma\le H_0t\}\,dt/t.
$$

The orientation factor on the right is that of the **original** vacuum. The numerator uses only $Z_4\le\int W e^{-S_W/g^2}dU$. Jensen at the common positive measure bounds the remaining denominator's modulus exactly as in §2. In particular, if that single original expected count is at most $A V t^3+B(Nt)^\gamma$ with $0<\gamma<2k$, the integral including its factor $1/2$ is at most

$$
\frac{A V}{2n^3}\left(\frac13+\frac1{2k-3}\right)
+\frac{B}{2}(N/n)^\gamma\left(\frac1\gamma+\frac1{2k-\gamma}\right).
$$

Choose $n$ within a fixed bounded distance of $N/k$ while retaining oddness and $k(n-1)<N$. At fixed $k$ this is bounded by $C N$. The two hypotheses still needed on the interacting trajectory are the original-sign loss bounded by $CN$ and the indicated count estimate (or the weaker integrated estimate itself). The inequality does not require a configurationwise gap, orientation agreement across spin structures, or a comparison of two normalized signed ensembles.
