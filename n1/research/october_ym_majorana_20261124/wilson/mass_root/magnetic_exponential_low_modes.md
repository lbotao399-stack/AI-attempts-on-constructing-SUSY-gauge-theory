# Exponentially accurate magnetic Wilson modes at prescribed negative mass

There are absolute $c,C,\delta_*>0$ such that for $0<\delta<\delta_*$ with $N^{-2}$ sufficiently small compared with $\delta$, a quantized original two-plane compact flux has $B/\delta$ between $1/2$ and $2$, and at least $(BN^2/(2\pi))^2$ Majorana singular pairs of $D_W(-\delta)$ lie below

$$
                           C e^{-c/\delta}+C/N^2 .                  \tag{1}
$$
For the repeated pin subtract $6V_j$ pairs. In particular at the **specified** bare mass $\delta=bK_0/\log N$, some $\alpha>0$ depending only on $bK_0$ gives at least $c_{b,K_0}N^4/(\log N)^2$ pairs below $N^{-\alpha}$ for all sufficiently large $N$. This places the [all-history magnetic obstruction](magnetic_low_rank_sharpness.md) at the polynomial spectral thresholds used in the [signed high-multiplicity comparison](physical_singular_multiplicity.md).

## Growth of the Wilson correctors

Use the two boson and two spin oscillators of the [finite-order recursion](magnetic_all_order_low_modes.md). Let $P$ be the ground projection in one copy, $P_{\le n}$ the projection onto total oscillator-spin levels up to $n$. The normalized correction $u_j$ has total level at most $3j$. Indeed $A_l$ shifts this level by at most $l+1$, the inverse of $K_1$ preserves level, and $3(r-l)+l+1\le3(r-1)$ for $l\ge2$ in the recursion for $u_{r-1}$.

For a universal $C_0\ge1$ and all $l\ge2,j\ge0$,

$$
 \|K_1^{-1}(1-P)\gamma_*A_l P_{\le3j}\|
       \le C_0^l\sqrt{(j+l-1)!/j!},\qquad \|A_l^\dagger u_0\|\le C_0^l.     \tag{2}
$$
To see the first estimate expand a power of one normalized derivative into at most $2^l$ boson words, with a bounded spin creation or annihilation for an odd $l$. Each such word has a fixed total-level shift and maps different input levels to orthogonal outputs. On level $n$, its norm before $1/l!$ is at most $C^l(n+l+1)^{l/2}$. If $n\ge2(l+1)$, its final level is at least $n/2$, so the inverse of $K_1$ removes a factor at least $\sqrt n$. This gives $C^l n^{(l-1)/2}/l!$, bounded by the right side of (2) for $n\le3j$. For $n<2(l+1)$ use $\|K_1^{-1}(1-P)\|\le1$, then $(3l+4)^{l/2}/l!\le C^l$. The second estimate follows by applying the same word bounds to the ground without the inverse, including $1/l!$.

There exist fixed $A,C_1$ such that for all orders,

$$
         \|u_j\|\le A^j\sqrt{j!},\qquad |d_l|\le C_1 A^{l-2}\sqrt{(l-2)!} .      \tag{3}
$$
In calculating $d_r$ every earlier mass contribution has zero ground projection by $u_j\perp u_0$ for $j>0$. Thus (2) and the preceding $u$ bounds give

$$
 |d_r|\le A^{r-2}\sqrt{(r-2)!}\sum_{l=2}^r C_0^l A^{2-l}
          \le 2 C_0^2 A^{r-2}\sqrt{(r-2)!}\quad(A\ge2C_0).
$$
For $u_{r-1}$ the sum of linear terms, divided by $A^{r-1}\sqrt{(r-1)!}$, is at most $\sum_{l\ge2}C_0^l/A^{l-1}$ by the first estimate of (2). The lower mass terms before division cost at most

$$
 C_1 A^{r-2}\sqrt{(r-2)!}
             \sum_{a=0}^{r-2}\binom{r-2}{a}^{-1/2} .
$$
The binomial sum is uniformly bounded: take the two endpoints and two adjacent terms, and bound each interior inverse square root by $\binom{r-2}{2}^{-1/2}$. A sufficiently large universal $A$ makes the sum of the two relative bounds at most one. This proves (3) by induction, without dependence on the magnetic multiplicity.

## Truncation and sampling

For a small prescribed $\delta$, choose an even $J$ of order $c_0/\delta$, with a fixed sufficiently small $c_0>0$. It can be chosen so $A_1 \sqrt{2\delta(J+6)}\le1/4$ for all small $\delta$, where $A_1$ exceeds $A$ and the universal shift-expansion constants below. Use $s=\sqrt B$ for any $\delta/2\le B\le2\delta$. Keep $v=\sum_{j=0}^{J-1}s^j u_j$ and the mass polynomial $d(B)=\sum_{l=2}^J d_l s^l$. Each $\|s^j u_j\|\le4^{-j}$, while the ground component is exactly one. Any fixed number $k$ of unscaled derivatives costs $C_k s^k$ on $v$: the extra normalized derivatives grow at most $C_k(j+k)^{k/2}$ and this is summable against $4^{-j}$.

On the $j$th input term expand each unit displacement through degree $J-j$. Its integral Taylor remainder has norm at most $s^l\|D_i^l u_j\|/l!$, with $l=J+1-j$. Successive normalized derivatives on input levels at most $3j$ have norm at most $C\sqrt{3j+r}$ at step $r$. Hence $\|D_i^l P_{\le3j}\|/l!\le C^l\sqrt{(j+l)!/j!}$. After the input factor $s^j$ and (3), the summed shift remainders cost at most

$$
      s^{J+1}\sqrt{(J+1)!}\sum_{j=0}^{J-1}A^j C^{J+1-j}\le C e^{-cJ}.
$$
Every polynomial coefficient through degree $J$ cancels exactly. The remaining mass-product terms have $j+l>J$ and total norm at most $C J^2 4^{-J}$ by (3). For a fixed $k\le6$ extra unscaled derivatives the same Taylor bounds gain at most $C_k(1+J+k)^{k/2}$ times a bounded power of $s$. This follows by commuting a derivative past a unitary displacement of length at most one, which introduces the constant curvature $s^2$, and bounding each extra normalized derivative on levels up to $3J+k+2$. The mass-product tails satisfy the same bound. Thus the continuum residual and its first six covariant derivatives are bounded by $C e^{-c'J}$ after decreasing $c'$. These are bounds on every superposition in the degeneracy space with its original norm as factor.

Apply the [unit-grid Fourier sampling inequality](physical_low_singular_review.md) to both $v$ and its exact residual, with five derivatives of their squared norms. The sampled trial norm is bounded below uniformly and its residual on the true Wilson links is at most $Ce^{-c'J}$. Thermal boundary conditions are included in the smooth sections, and their scalar squared norms are periodic as required for the sampling estimate.

Since odd $d_l$ vanish and $d_2=1$, (3) gives uniformly on this $B$ interval $d(B)=B+O(B^2)$ and $d'(B)=1+O(B)$. In detail for $l\ge4$, $|d_l|s^l\le C B^2(A\sqrt{BJ})^{l-4}$ using $(l-2)!\le 2!J^{l-4}$. After one derivative the extra factor is at most $l/(2B)$, retaining a summable geometric series. There is a unique $B$ near $\delta$ with $d(B)=\delta$. Round this $B$ to the nearest permitted $4\pi/N^2$ multiple, still inside $[\delta/2,2\delta]$ when $N^{-2}/\delta$ is small. The mass mismatch is at most $C/N^2$. The two charged trial spaces, singular-value min–max, and intersection with the terminal pin kernel now give (1). Any fixed $0<\alpha<\min(2,c/(bK_0))$ works on the specified logarithmic sequence after absorbing the constant prefactors. The gauge action divided by $g_N^2$ still has order $N^4/\log N$ there; an open neighborhood at each finite $N$ retains the count at a strictly larger threshold. A bound on the **integrated** signed source cost for these neighborhoods requires their gauge weight.
