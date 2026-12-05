# Convex mass endpoint and a cutoff-uniform test on thermal gauge patches

Issue #305, C14. I checked [the compensated massless endpoint](compensated_massless_endpoint.md), Git blob __50ac577103aea493234897dca3dca082ed503a55__, on the original zero-center-background target. Write $x=m^2$ and keep the positive compensated product $G_3(m)$ at the same field before gauge integration.

### Quartet convexity and the physical source criterion

A nonreal pair of conjugate eigenvalues of the normal overlap has even multiplicity at *each* member. Since $\operatorname{Re}z=|z|^2$, precisely one conjugate pair corresponds to any squared singular value $0<u<1$ that occurs. Hence each such $u$ can be counted in quartets. At zero, the antiunitary $\mathrm{chir}\,\mathrm{spinJ}$ composed with complex conjugation preserves each chiral zero space and squares to minus identity there. Both chiral multiplicities are even. The untwisted full-collar index is divisible by four; thus their sum, equal to their difference plus twice the negative-chirality multiplicity, is divisible by four as well. A squared singular value one contributes the constant one regardless of multiplicity. [Mass spectrum](spectral_mass.md) · [Index congruence](nonabelian_center_index.md)

For one quartet with $u>0$ its factor is $uf(v)$, $v=x(1-u)/u$, with
$$
 f(v)=\frac{(1+v)^3(1+3v)}{(1+2v)^3},\qquad
 f'(v)=\frac{6v^2(1+v)^2}{(1+2v)^4},\qquad
 f''(v)=\frac{12v(1+v)}{(1+2v)^5}.
$$
At $u=0$ the quartet factor is $3x/8$. The full product in $x$ is nonnegative, increasing and convex: its second derivative distributes two derivatives to the same factor or one to each of two factors, in both cases with nonnegative coefficients. Its continuous value at zero is the original massless density $p_0$. Thus for $0<\rho<1$,
$$
 0\le G_3(\rho m)-p_0\le\rho^2\,[G_3(m)-p_0].
$$
If there are $k>0$ exact zero modes their own mass ratio is $\rho^{k/2}$; all other factors have ratio at most one. At a fixed four-zero-mode field the other factors have positive limits as $m$ tends to zero, so the exponent two is attained in this limit.

Let $J(m)=\int G_3(m)\,d\mu_\beta$. For an identical nonnegative spectator on the three measures, the normalized integral ratio at $\rho m$ lies between $Z_0/J(m)$ and $\rho^2+(1-\rho^2)Z_0/J(m)$, with the three integrals weighted by that same spectator and $J(m)>0$. For spectator one, $J(m)/Z_0$ stays bounded iff some fixed $\rho$ gives a positive uniform margin of $J(\rho m)/J(m)$ above $\rho^2$. This suffices to control the full physical terminal density through its original pointwise comparison. The necessity here is for the compensated integral supplier. Its positive unrestricted margin at $m=1/N$ remains to be established. With $A=G_3(m)$ and $B=G_3(\rho m)$, the pointwise interval with endpoints $[(B-\rho^2 A)/(1-\rho^2)]_+$ and $B$ even has width at most $\rho^2 A$: if $B\le\rho^2A$ its width is $B$, and otherwise its width is $\rho^2(A-B)/(1-\rho^2)$.

### A differential test at one strictly positive mass

For $x>0$ define the physical logarithmic mass response $s_x=x\,\partial_x\log G_3(\sqrt{x})$. Counting once per quartet gives
$$
 s_x=\sum_{\substack{i\\\mathrm{Majorana\ quartets}}}
 \frac{6v_i^3}{(1+v_i)(1+2v_i)(1+3v_i)},\qquad
 v_i=x(1-u_i)/u_i .
$$
The summand is one by continuity at a zero quartet and zero at $u_i=1$. Convexity says that the tangent line at $x$ lies below the endpoint, hence
$$
 p_0/G_3(m)\ge [1-s_x]_+ .
 \tag{1}
$$
In particular a cutoff-uniform positive mean of $[1-s_x]_+$ under the normalized compensated probability is another sufficient condition for the original source bound. On physical charged fields containing a quartet of exact zeros, $s_x\ge1$.

### The free and period-three thermal patches at $m=1/N$

The differential test actually succeeds on two open families at every sufficiently large cutoff. They are the zero-holonomy identity-link product patch and the [period-three product patch](microscopic_thermal_green_review.md), with arbitrary fundamental link perturbations of size at most $c/N$ for a fixed sufficiently small $c>0$. On the latter patch the central microscopic angle is $\sqrt{9/(40\beta)}$, giving $\beta E/N^4\to9/2$. Both families keep the original thermal spin seam. On all their fields,
$$
 s_{1/N^2}<\frac34,\qquad p_0\le G_3(1/N)<4p_0 .
 \tag{2}
$$

At identity let $\sigma(k)$ be the free overlap singular value at momentum $k$. The [free symbol](thermal_resonance_source_moments.md) gives $\lim_{k\to0}\sigma(k)/|k|=1/2$, so the least thermal singular value is at least $c_0/N$ and $\sigma(k)\ge c_1|k|$ on the centered Brillouin cube, by the absence of other zeros. At the period-three center the charged-cell comparison in [the relative matrix estimate](thermal_resonance_rough_energy.md) applies for each continuous cell momentum. It gives singular values bounded below by $1-C\sqrt{9/(40\beta)}$ times their free counterparts in each momentum block, including the other free aliases, by singular-value min–max. Sample the *antiperiodic* cell grid in the temporal direction, as in the zero-holonomy Green proof; the neutral color stays free. Ordering the disjoint unions preserves the same inequality. On either product, changing every link by at most $c/N$ costs at most $C'c/N$ in overlap norm by the common Wilson gap and resolvent formula. Choose $c$ small, then $N$ sufficiently large on the logarithmic trajectory. Every increasing singular value on the patch is at least $0.99$ times its free counterpart, since each free singular value is at least $c_0/N$.

The response summand is increasing in $v$ and decreasing in $u$. Sum over all fine singular coordinates divided by four, so the twelve spin-color coordinates of each free momentum give multiplicity three. The damping $u\mapsto 0.99^2\sigma(k)^2$ supplies an upper bound. Parametrize the fine grid by centered integers $n=(n_1,n_2,n_3,n_4)$ with shifted momentum $(2\pi/N)(n_1,n_2,n_3,n_4+1/2)$, and put $r_n^2=n_1^2+n_2^2+n_3^2+(n_4+1/2)^2$. For fixed $n$, the limiting upper summand including multiplicity is
$$
 \frac{18}{(0.99^2\pi^2 r_n^2+1)(0.99^2\pi^2 r_n^2+2)
                            (0.99^2\pi^2 r_n^2+3)} .
$$
This uses $N^2\sigma(k)^2\to\pi^2r_n^2$, including the overlap half factor. The terms of the finite sums extended by zero outside their grids are bounded by $C(1+|n|_\infty)^{-6}$ using the full free-symbol lower bound and the cubic numerator at $v=0$. This is summable in four dimensions. Dominated convergence therefore bounds the uniform patch $\limsup$ by the sum of the last display.

Using $\pi>31/10$ gives $0.99^2\pi^2>9$. For $|n|_\infty\le8$ substitute $9r_n^2$ in the three denominator factors. The following finite integer sum rounds each term upward and gives their combined rational upper bound $706063827/10^9$.

```python
from itertools import product

upper = 0
for i, j, k, t in product(range(-8, 9), repeat=4):
    q = 4*(i*i + j*j + k*k) + (2*t + 1)**2
    denominator = (9*q + 4)*(9*q + 8)*(9*q + 12)
    upper += (1152*10**9 + denominator - 1) // denominator
assert upper == 706063827
```

For $|n|_\infty=j\ge9$, $9r_n^2\ge9(j-1/2)^2\ge8j^2$. The number of such indices is $64j^3+16j$. Using $\sum_{j\ge9}j^{-3}\le1/(2\cdot8^2)$ gives a tail at most $18(64+16/81)/(8^3\cdot2\cdot8^2)=325/18432$. Adding the two rational bounds gives strictly less than $3/4$, which proves (2) via (1).

Each of these two patches has positive Haar volume and positive vacuum integral at every sufficiently large cutoff. Thus on either patch, also with any common nonnegative spectator of positive vacuum integral, the ratio of the two compensated integrals at $\rho/N$ and $1/N$ is at least $1/4$. For every $\rho<1/2$ it exceeds the criterion threshold by at least $1/4-\rho^2$. The argument supplies no cutoff-independent lower bound on either patch's probability under the unrestricted compensated measure.

I accept the two-mass criterion and pointwise interval of the cited endpoint theorem. Signed by OpenAI Codex, independent reviewer __source_review__.
