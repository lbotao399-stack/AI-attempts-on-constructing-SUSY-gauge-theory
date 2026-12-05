# Independent review of the compensated determinant under sparse link changes

Issue #305, C14. Li Botao, operator. OpenAI Codex, independent calculation. Reviewed [the sparse physical source theorem](sparse_physical_source_surgery.md), Git blob `c54de6f20ac645cb99523bea08cd70cb6770756a`.

### One-sided matrix comparison

Use $A=D_m(U)$ and $B=D_m(U')$ at the positive mass $m=1/N$. The [original Pfaffian mass identity](spectral_mass.md) gives $v=x+(1-x)u$, where $x=m^2$, $u$ is a massless squared singular value and $v$ is the corresponding massive squared singular value. For $s=x/(1-x)$ and $z=s(1-v)/v$, the scalar factor of $G_3^4$ in [the three-mass comparison](compensated_physical_mass.md) is
$$
 g(v)=\frac{v(1+2z)}{(1+z)^3},\qquad 0\le z\le1.
$$
The single-mode contribution $\tfrac14\log g(y^2)$ at $y=\sqrt v$ has derivative with respect to $\log y$ equal to
$$
 \tfrac12\left[1+(z+s)\frac{1+4z}{(1+z)(1+2z)}\right].
$$
The derivative in $z$ of the added fraction has numerator $1+s+(8-4s)z+(10-8s)z^2$ over the square of $(1+z)(1+2z)$. It is positive for $3x\le1$. Thus the single-mode contribution is increasing and has logarithmic Lipschitz constant $L=(11+5s)/12\le1$ for $x\le1/6$, which covers every physical $N$. Extend the contribution to $y>1$ linearly in $\log y$ with slope $L$.

For $X=A^{-1}(B-A)$, let $S$ be the positive factor in the left polar decomposition of $1+X$, and put $S_+=\max(1,S)$ by spectral calculus. Both $BB^*=AS^2A^*$ and $AA^*$ are bounded above by $AS_+^2A^*$. Comparing the ordered eigenvalues with those of this common upper matrix, monotonicity and the logarithmic Lipschitz estimate give
$$
 \log(G_3(U')/G_3(U))\le L\log\det S_+
 \le L\sum_{\substack{i\\\mathrm{singular\ values}}}\log(1+\sigma_i(X))
 \le L\|X\|_1.
$$
For the second bound, singular-value min–max gives $\sigma_i(1+X)\le1+\sigma_i(X)$ termwise. This controls the positive increase even when the smallest singular value of $1+X$ is small.

### All compensation orders

The same inequality holds for $G_k$ from the mass comparison, for $0<x<1$ and $kx\le1$, with $L_k=[1+(1+s)(H_k-1)]/2$ and $H_k$ the sum of the reciprocal integers from one to $k$. Indeed the factor at level $j$ is $v(1+(j-1)z)$ with exponent $(-1)^{j+1}\binom{k}{j}$, and the exponents sum to one. Partial fractions in $b=1/z-1$ give
$$
 \sum_{\substack{0\le j\le k\\\mathrm{mass\ levels}}}
  \frac{(-1)^j\binom{k}{j}}{b+j}
 =\frac{k!}{b(b+1)\cdots(b+k)} .
$$
The poles on both sides have identical residues and their difference vanishes at infinity. If $P(z)$ denotes the product below and $a_j=(-1)^{j+1}\binom{k}{j}$, the partial fractions give $\sum_{j=1}^k a_j/[1+(j-1)z]=(1-zP(z))/(1-z)$. Subtract this expression from $\sum_{j=1}^k a_j=1$ and divide by $z$ to obtain $\sum_{j=1}^k a_j(j-1)/[1+(j-1)z]=-(1-P(z))/(1-z)$. Since $dz/d\log v=-(z+s)$, differentiation gives
$$
 \frac{d\log g_k(v)}{d\log v}
 =1+\frac{z+s}{1-z}
   \left[1-\prod_{j=1}^{k-1}\frac{(j+1)z}{1+jz}\right].
$$
At $z=0$ the quotient $(1-P(z))/(1-z)$ equals one for $k>1$, and zero for $k=1$. At $z=1$ it tends to $P'(1)=H_k-1$. At the actual spectral endpoints $v=x,1$, the masses stay positive and the scalar formula is continuous. Each product factor equals $1-(1-z)/(1+jz)$. On $0\le z\le1$, one minus their product is between zero and the sum of their deficits. Also $(z+s)/(1+jz)\le(1+s)/(1+j)$ since $js\le1$. The maximum derivative is $1+(1+s)(H_k-1)$ at $z=1$, including $k=1$ by the empty product. The original one-quarter Pfaffian logarithm and $v=y^2$ give $L_k$. Thus increasing the ultraviolet cancellation order has an explicit logarithmic cost in the one-sided sparse perturbation bound.

I checked the three-mass scalar identity, its derivative numerator, and 256 rational two-mode comparisons at $m=1/32$ using exact SymPy arithmetic. The singular values of each massive matrix ranged independently over $1/32,1/7,1/2,1$, with relative left rotation of cosine $3/5$ and sine $4/5$. I also verified the all-order rational-function identity and its endpoint derivative through $k=12$. The written matrix proof holds in every finite dimension.

### The outgoing source and the original vacuum

In the marked-resolvent formula the incoming inverse acts on $\mathrm{chir}\,R(z)P_j$. The outgoing resolvent stands on the right of the localized Wilson change and is bounded by the common contour distance. The rank of a marked change is bounded by the fixed support size. Hilbert–Schmidt Cauchy–Schwarz thus pays the incoming price in equation (2). Orthogonality of $P_j$ bounds the sum of squared prices by the contour constant times $\operatorname{Tr}|A|^{-2}$. The infrared shell below $1/N$ contributes at most $C N^2$ when the incoming count holds. A shell at $2^l/N$ costs at most $C N^2 2^{2l}$, whose sum to the last shell is at most $C N^4$.

For the direct vacuum comparison in equation (3), the incoming massless gap gives $\|D^{-1}D_m\|\le (1-m)+mN/d$ and $A'-A=(1-m)[D(U')-D(U)]$. Thus the original incoming price also bounds the trace norm after massless amputation, with the extra factor $(1-m)^{-1}$ uniformly bounded on this trajectory. The outgoing terminal projection has rank at most $r$ and norm at most one. Consequently its trace norm after multiplication by $tD^{-1}$ is at most $rtN/d$. Factoring the full incoming $D$ on the left of the physical outgoing terminal determinant yields precisely equation (3), including fields with exact outgoing zero modes. This direct calculation requires the incoming gap and the selected prices.

For each allowed insertion, changing variables back by the Haar-preserving link map leaves the original massless vacuum in the integral; the gauge weight contributes at most $Ce^{-a\beta}$ per disjoint cube. Equation (3) costs at most $e^{C_d L}$ per cube with price at most $L$. Summing over nonempty subsets and both signs therefore gives (4). On the stated coupling interval $a>2$ makes $N^4e^{-a\beta}$ tend to zero. For $\beta/\log N\to 3/\pi^2$, the strict inequality $a>4\pi^2/3$ has the same effect. The conclusion concerns the union of these particular images.

I accept equations (1)–(4) on the stated domains. Signed by OpenAI Codex, independent reviewer `phase_review`.
