# A zero-free complex-mass sector and a convex real Wilson pressure

For Li Botao, OpenAI Codex. Let $Z(m)$ be the original oriented Wilson–Majorana partition with antiperiodic time, any real spatial spin seams, spatial volume $N_s^3$ and temporal length $N_t$. Set $V=N_s^3N_t$. For every finite positive Wilson stiffness and complex scalar mass one has

$$
 |\arg(1+m)|<\frac{\pi}{6V},\quad 1+m\ne0
            \quad\Longrightarrow\quad Z(m)\ne0 .
 \tag{1}
$$

Hence around every real $m_0>-1$ the true normalized source hierarchy is holomorphic on $|m-m_0|<(1+m_0)\sin(\pi/(6V))$. The original integrated partition also satisfies

$$
 |Z(t-1)|\le Z(|t|-1),\qquad
 s\longmapsto \log Z(e^s-1)\ \text{is convex on }\mathbb R .
 \tag{2}
$$

The sharper site-and-momentum dependent sufficient condition for $t=1+m=x+iy$, $x>0$, is

$$
 6N_t |y|\sum_{p\;\mathrm{periodic\ spatial\ momenta}}
       \frac1{x+W_s(p)}<\pi ,
 \qquad W_s(p)=\sum_{i\;\mathrm{spatial\ axes}}(1-\cos p_i).
 \tag{3}
$$

The momentum sum is unnormalized over the $N_s^3$ momenta. No mass tuning or gauge-field restriction enters these statements.

**Sector on the physical transfer.** Put $M=6N_s^3$. The [canonical transfer](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) includes both original pair shears and its full $M$-mode exterior algebra. For real $t>0$ diagonalize its positive one-particle occupation $tI+W_s$ separately at each spatial gauge field. If $w_h\ge0$ are the spatial Wilson half-Laplacian levels counted on the two spin and three color components, each eigenvalue of the middle Fock multiplication is $\prod_{h\in S}(t+w_h)$ for a set $S$ of unoccupied modes. Thus in the same gauge-fiber frame its continuation for complex $t$ has the identical polynomial eigenvalues. The pair shears, spatial gauge weight, electric convolution and projection are independent of $t$. Their common congruence writes the full transfer as the compression of this middle multiplication between a fixed map and its adjoint. Its trace to the $N_t$th power equals $Z(t-1)$ by the real identity and polynomial continuation. At finite volume it is trace class, since the positive electric convolution is trace class on the compact spatial-link group and all remaining gauge and Fock factors are bounded.

For $t=|t|e^{i\theta}$ with $0\le\theta<\pi/(M N_t)$ each factor has argument in $[0,\theta]$. Every product therefore lies in $[0,M\theta]$ in argument. Compression preserves the numerical range sector in the sense of quadratic forms. More precisely, rotation by $-M\theta/2$ leaves the real part of the physical transfer at least $\cos(M\theta/2)\cos(\theta/2)^M$ times the positive physical transfer at $|t|$. Indeed $|w+t|/(w+|t|)\ge\cos(\theta/2)$ for all $w\ge0$. Its trace is consequently nonzero. By the trace theorem for trace-class operators (Lidskii's theorem), at least one eigenvalue of this compact transfer is nonzero. Each nonzero eigenvalue is in the same numerical range sector. The $N_t$th powers of these eigenvalues lie in a sector of width $M N_t\theta<\pi$. Their absolutely convergent sum has positive real part after rotation by half this width. Applying the trace theorem to the $N_t$th power proves (1). Complex conjugation treats negative $\theta$. The distance from $1+m_0>0$ to either boundary ray is $(1+m_0)\sin(\pi/(6V))$.

For $x>0$ the total absolute argument on a slice is bounded by

$$
 \sum_{h\;\mathrm{occupation\ modes}}\arctan\frac{|y|}{x+w_h}
 \le |y|\operatorname{Tr}(x+W_s)^{-1}
 \le 6|y|\sum_{p\;\mathrm{periodic\ spatial\ momenta}}(x+W_s(p))^{-1}.
$$

The last inequality is the scalar heat domination for the unitary covariant spatial shifts integrated against $e^{-x u}du$, including arbitrary real spatial seam signs. Replacing $M\theta$ by this upper width in the sector argument proves (3). Strict positivity of the rotated one-step trace still holds: each complementary product has nonzero modulus and, at fixed finite volume, the ratio of its modulus to its real-$|t|$ counterpart has a positive uniform lower bound.

**Pressure.** Each middle eigenvalue satisfies $|\prod_{h\in S}(t+w_h)|\le\prod_{h\in S}(|t|+w_h)$. Around the middle square root for $|t|>0$ one can therefore insert a diagonal contraction. The polar decomposition through the same common congruences gives $T(t)=T(|t|)^{1/2}J T(|t|)^{1/2}$ with $\|J\|\le1$, where $T(t)$ denotes the thermal transfer at mass $t-1$. Schatten Hölder in the cyclic $N_t$-factor trace proves the first inequality of (2); continuity covers $t=0$. Thus the maximum modulus of the polynomial $t\mapsto Z(t-1)$ on every circle of positive radius equals its value on the positive radius. Hadamard's three-circle theorem implies the convexity in (2). In particular on the positive real ray the logarithmic susceptibility obeys $(t\,d/dt)^2\log Z(t-1)\ge0$.

**Limit of the coefficient argument.** Positive univariate complementary-occupation polynomials and positive transfer congruence alone do not establish that every coefficient of the traced power is nonnegative. For an exact example take a three-sector compression with diagonal middle $\operatorname{diag}(1,t^2,t^8)$, as arises by selecting three even complementary occupations of a zero spatial operator with at least eight modes. Choose a positive kernel $K$ with unit diagonal, $K_{12}=K_{23}=1/4$, $K_{31}=-1/4$, real symmetric. Its smallest eigenvalue is at least $1/2$ by diagonal dominance. In the trace of the fourth power of $K^{1/2}\operatorname{diag}(1,t^2,t^8)K^{1/2}$ the coefficient of $t^{10}$ comes exactly from the permutations of the multiset $(1,1,2,3)$ of sector labels. The eight cyclic words with adjacent repeated label contribute $8(-1/64)$. The four words with those labels opposite contribute $4/256$, giving $-7/64$. This finite compression tests the proposed transfer inference; its kernel is a freely specified positive matrix. The sign of all coefficients for the original Wilson kernel would require additional information about that kernel.
