# Strictly positive local gauge approximation with polylogarithmic coefficients

Human operator Li Botao. OpenAI Codex. Use the cubic physical refinement and $|m|\le1$, $m\ge-(1-\eta)d_0$ for fixed $0<\eta<1$ in the [local gauge law](local_gauge_law.md). All statements below are for sufficiently large $N$, $V=N^4$. The approximation preserves the normalization of the signed vacuum up to relative error smaller than any prescribed power of $N^{-1}$. Every term is real analytic in the links at fixed cutoff and the weight is strictly positive on the entire compact torus.

Write $d'=(1-\eta/2)d_0$ and $h=m+d'\ge\eta d_0/2$. Use the degree $n=\lceil (M/h)(\log N)^2\rceil$, with $M=9$, and $c,q,z,P_n$ at this $h$ in the local gauge law. With $B=D^\dagger D$ let $t_{x,j}$ be the real trace of the site-diagonal $12\times12$ block of $T_j(z(B))$, divided by twelve. The scalar logarithm in (3) of that proof is $3V\log c-6\sum_{x,j}q^jt_{x,j}/j$, with $x$ running over sites and $1\le j\le n$ over polynomial degrees. Replace each $t_{x,j}$ by

$$
s_b(t_{x,j})=t_{x,j}\big[1+(t_{x,j}/2)^{2b}\big]^{-1/(2b)},
\qquad b=\lceil(\log N)^2\rceil .
$$

This real analytic function is bounded by two on the real line. On $|t|\le1$, $|s_b(t)-t|\le 2^{-2b}/(2b)$ by the mean-value theorem. Denote the resulting positive unnormalized gauge density, including $e^{-\beta E}$, by $W$. On any field with $H_0>d'I$, its logarithm differs from $\log(e^{-\beta E}P_m)$ by at most

$$
u_N=D_n+6V[-\log(1-q)]\,2^{-2b}/(2b),
$$

where $D_n$ is (2) of the local law. Here $\|T_j(z(B))\|\le1$ because all singular values lie in $[h,M]$. Every fixed power of $N$ times $u_N$ tends to zero.

Use the Neumann partition from the signed proof, distributing each period among lengths between $L$ and $2L$ as evenly as possible. Translate each of its distinct rectangular shapes through every base. The resulting list $\mathcal B$ has at most $16V$ boxes, contains the partition, and is invariant under translations. Let $H_{0,B'}$ denote the internal covariant Neumann operator of a box $B'$ on this list. If all its local eigenvalues exceed $d_0$ for every box, call the field good. In each $F_k$ law the complement has probability at most $e_N=16V2^{-2L^4}$, by the box bound and union. Each good field has $H_0>d_0I$.

For a change of any or all internal links in one partition box the oscillation of $\log W$ is at most

$$
R_N=48\beta(2L)^4+
24\sum_{\substack{1\le j\le n\\\mathrm{Chebyshev\ degrees}}}
       \frac{q^j}{j}(2L+4j+2)^4 .
$$

At most $24(2L)^4$ plaquettes meet these internal links and their energies are in $[0,2]$. Each centered trace can change only if a hop of a word of length at most $2j$ can reach the box. Its coefficient changes by at most $24q^j/j$. These counts also upper bound the periodic incidences. Since $L\le C(1+\log N)^{1/2}$, $(1-q)^{-1}\le C(1+\log N)$, and $\sum_{j\ge1}j^3q^j=q(1+4q+q^2)/(1-q)^4$, one has $R_N\le C(1+\log N)^4$.

Put $\tau=2(R_N+\log(2V)+2b+2)$ and $\alpha=2[b+\log(192V(2L)^4\tau)]/(d_0-d')$. The new unnormalized density is

$$
W_{\rm all}=W\exp\left[-\tau
  \sum_{\substack{B'\in\mathcal B\\\mathrm{translated\ boxes}}}
 \operatorname{Tr}\left(I+
 \exp\{\alpha[H_{0,B'}-(d_0+d')I/2]\}\right)^{-1}\right].           \tag{1}
$$

Here the trace acts on the inverse matrix. Real compact links give Hermitian Neumann matrices, whose matrix denominator is everywhere invertible. All terms are translation and gauge invariant after summing their centers. A block whose spectrum lies strictly above $d_0$ contributes at most $12(2L)^4\tau e^{-\alpha(d_0-d')/2}$. On the common good set the entire subtracted exponent is between zero and $e^{-b}$. The parameters $\tau,\alpha$ are bounded respectively by $C(1+\log N)^4$ and $C(1+\log N)^3$. The ranges in fine lattice units are bounded by $C(1+\log N)^3$.

**Mass off the good set.** Let $W_{\rm part}$ use only the boxes of the single disjoint partition in (1). Then $W_{\rm all}\le W_{\rm part}$. Under its normalized law condition on all links except the internal links of one partition box. The other partition penalties are constant. Under product Haar on this box the event $H_{0,B'}>d_0I$ has probability at least $1-2^{-2|B'|}\ge1/2$: the proof of the local test applies with constant source weight $F_{6V}=1$, $\beta=0$, and the smaller threshold $d_0(\beta)\le d_0(0)$. It uses only the private links strictly inside that cube. The conditional denominator therefore costs at most a factor two, $e^{R_N}$ in oscillation, and $\exp(e^{-b})$ for the penalty on that Haar-good set. On the event of an eigenvalue at most $d'$, the chosen box contributes at least $\tau/2$. Thus the normalized probability of at least one such partition failure is bounded by

$$
v_N=2V\exp(R_N+e^{-b}-\tau/2)\le e^{-2b}.
$$

On its complement, restoring crossing edges gives $H_0>d'I$, hence $W_{\rm part}\le W\le e^{u_N}e^{-\beta E}|P_m|$. The total mass of $W_{\rm part}$ is at most $e^{u_N}Z_{\rm abs}/(1-v_N)$, where $Z_{\rm abs}=\int e^{-\beta E}|P_m|dH$. The mass of $W_{\rm all}$ off the common good set is consequently bounded above by

$$
e^{u_N}\left[e_N+\frac{v_N}{1-v_N}\right] Z_{\rm abs}.
$$

The two terms bound failures on the complement of the partition failures and on the partition failures themselves. There is no conditioning assumption for overlapping translated boxes.

On the common good set the density (1) divided by the true positive density is between $e^{-u_N-e^{-b}}$ and $e^{u_N}$. Outside that set the original signed absolute mass is at most $e_N Z_{\rm abs}$, and $Z_m\ge(1-2e_N)Z_{\rm abs}$. These inequalities prove that the integral of the absolute difference of the two **unnormalized** densities divided by $Z_m$ is at most

$$
\frac{e^{u_N+e^{-b}}-1+e_N+e^{u_N}[e_N+v_N/(1-v_N)]}{1-2e_N}.       \tag{2}
$$

This proves the asserted relative partition estimate and bounded-spectator comparison.

For every fixed source degree use the range-$2n-1$ covariance in the [local gauge law](local_gauge_law.md). On all fields its norm is at most $2n/M$. Indeed $|p_n(x)|\le1$ on $[0,M^2]$ and Markov's polynomial inequality gives $|p'_n(x)|\le2n^2/M^2$. The singular-value multiplier $|1-p_n(s^2)|/s$ is at most $\min(2/s,2n^2s/M^2)\le2n/M$, including its continuous zero value. The skew projection preserves this norm bound. Under (1) the exceptional source mass is therefore at most its exceptional scalar mass times $(2n/M)^k$ on $2k$ unit rows, by orthonormalization. Under the original integral the exceptional mass is bounded by the $F_k$ comparison in (5) of the local law with $e_N$ in place of $\varepsilon$. On the common good set apply its same matching error with gap $h$. Each error times every fixed power of $N$ tends to zero; coefficients with polynomially bounded row norms and spectator norms are included. This proves a positive local representation to the stated accuracy on the signed window. The continuum flow of (1) and the source bounds at the true tuned mass remain open.
