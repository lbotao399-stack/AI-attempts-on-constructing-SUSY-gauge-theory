# Independent review of the finite-range three-mass factors

Issue #305, adjoint overlap, C14; input main `44e3d4238f76eaecacc2a88a260656ce64898617`. Li Botao (human operator), OpenAI Codex `/root/phase_review` (independent internal AI review). Take exactly the block projection $P$, the complement $F=1-P$, the gap $F D^*D F\ge chF$ on its range, and the thermal boundary conditions of [the local sampling proof](block_local_soft_space.md). Use the same $P$ for all masses and for both the exact and approximated matrices. Reviewed [the finite-range construction](finite_range_compensated_endpoint.md) at Git blob `6573cc0b13585645219a47bb8bc9dcd379ccfb42` and [its zero-mass endpoint](compensated_massless_endpoint.md) at `50ac577103aea493234897dca3dca082ed503a55`.

**Determinants.** Let $H=D^*D=\operatorname{Re}D$. An order-$n$ Wilson sign polynomial with norm error at most $\epsilon$ gives $H\le \operatorname{Re}D^{[n]}+\epsilon1\le H+2\epsilon1$. Thus
$$
 H_n=\frac{\operatorname{Re}D^{[n]}+\epsilon1}{1+2\epsilon},
 \qquad 0\le H_n\le1,\qquad \|H_n-H\|\le2\epsilon .
$$
At any squared mass $0<s\le1$, write $M=(1-s)H_n+s1$. The entire segment between $M$ and $(1-s)H+s1$ is at least $s1$. Integrating the derivative of its trace logarithm gives absolute log-determinant error at most $2d\epsilon/s$, where $d=12N^4$. With $A=FMF|_F$ and $B=FMP|_P$, one has $\alpha1\le A\le1$ for $\alpha=ch/2$ on sufficiently fine lattices with $2\epsilon\le1$. Indeed $F H_n F\ge chF/(1+2\epsilon)$. For the exact Schur complement $S=PMP-B^*A^{-1}B$ on $P$, minimizing the full positive form over the discarded variables gives $S\ge s1$.

Use $R_k=\sum_{l=0}^{k}(1-A)^l$ on the hard space and $S_k=PMP-B^*R_kB$. Scalar spectral calculus and $\|B\|\le1$ give
$$
 0\le S_k-S=B^*A^{-1}(1-A)^{k+1}B
 \le\frac{(1-\alpha)^{k+1}}{\alpha}1 .
$$
In particular $s1\le S_k\le PMP\le1$, since $R_k\ge0$. Define $T_k=-\sum_{l=1}^k\operatorname{Tr}_F(1-A)^l/l$. The omitted tail has a fixed sign:
$$
 0\le T_k-\log\det A
 \le \frac{\dim F}{(k+1)\alpha}(1-\alpha)^{k+1},\qquad
 0\le\log\det S_k-\log\det S
 \le\frac{\operatorname{rank}P}{\alpha s}(1-\alpha)^{k+1}.
$$
Here the first two sums are over polynomial degrees; an empty determinant is one. The local replacement $T_k+\log\det S_k$ for the complete log determinant therefore has absolute error at most
$$
 d\left[\frac{2\epsilon}{s}
       +\frac{(1-\alpha)^{k+1}}{\alpha s}\right].
$$
For $m=1/N$, $N^{-a}\le\rho\le1$ with fixed $a\ge0$, all three positive squared masses at both endpoints $m,\rho m$ obey $s\ge N^{-2-2a}$. For any fixed $p>0$ take $\epsilon\le N^{-(p+8+2a)}$ and $k\ge(p+8+2a)\log N/\alpha$. Because $h=\beta^{-1/2}$ and $\beta/\log N$ stays in a fixed compact positive interval, the error after charging the absolute three-mass exponents $(3+3+1)/4$ is at most $N^{-p}$ for all sufficiently large $N$. The exponent $-3/4$ reverses a one-sided determinant comparison, while the absolute log error survives. Exponentiation and integration of each positive factor against the common gauge weight give a factor between $e^{-2N^{-p}}$ and $e^{2N^{-p}}$ for the ratio of the two integrated replacements to the original two-positive-endpoint ratio.

**Link dependence.** The order-$n$ sign polynomial reaches $2n+1$ bonds with $n\le C_{p,a}\log N$ from the geometric sign tail. Each core projection is supported in its core and uses the links in the enlarged cube plus its original sign-polynomial halo. The side $L\le C\log N$ suffices. Extend $1-A$ by zero on $P$ as $F(1-M)F$, and the degree-zero hard identity as $F$. Every term of degree at most $k$ in these expressions is a product of at most $3k+C$ factors $P,F,M$. Each propagates at most $C(L+n+1)$ bonds, and each matrix entry requires links at most that distance from its input site after enlarging $C$ for the cube and its halo. Consequently each diagonal summand in $T_k$ and each matrix entry of the embedded $S_k$ is determined within fine graph radius
$$
 C(k+1)(L+n+1)\le C_{p,a}(\log N)^{5/2}
$$
when taking the least allowed $k$. Paths use the original periodic links and the prescribed gluino seam sign, also at wrapping cores. The matrix elements vanish for pairs farther apart than the stated radius. For a literal reduced array, choose a basis separately within each core by Gram–Schmidt of the first independent projected coordinate columns. Such a basis is Borel on each rank stratum and uses only the same nearby links. In ambient coordinates the expression $\det(S_k+F)$ equals the retained determinant without choosing any basis. Gauge changes preserve the determinant and the core-diagonal traces.

The spatial assertion concerns coefficient dependence and the sum of local traces. Taking the determinant of a finite-range retained matrix still couples the full retained field. The zero-mass inference uses the additional pointwise convexity proved in the pinned endpoint note. I checked its multiplicities: $\mathrm{chir}\,\mathrm{spinJ}$ followed by conjugation preserves each nonreal eigenspace and squares to $-1$, and chirality exchanges the conjugate eigenvalues. Thus each $0<u<1$ has multiplicity divisible by four in $D^*D$. At $u=0$ each chiral kernel has even dimension and their difference is divisible by four by the zero-center index theorem. For $u=1$ the factor is one. Integer products of the scalar increasing convex factors therefore obey the secant inequality all the way to $p_0$. In the finite-range bracket the negative term uses the *upper* estimate for the larger mass, and the lower bracket is clipped at zero. Writing $\varepsilon=N^{-p}$, direct subtraction gives interval width at most $[(e^{2\varepsilon}-1)+\rho^2e^{2\varepsilon}]G_3(m)/(1-\rho^2)$. This permits signed or complex spectators of modulus at most one in the absolute error estimate. A uniform lower bound for the original vacuum integral as a fraction of the compensated integral remains unproved. I accept both pinned results within these scopes.
