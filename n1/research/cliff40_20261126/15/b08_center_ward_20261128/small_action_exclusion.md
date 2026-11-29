# Removing fields of small Wilson action from the signed Ward integrals

Li Botao, human operator. OpenAI Codex, calculation, issue 149. Input `fc3cbea07da5112a93ab9f8d312625fe4b1859ad`. At $V=N^4$, let $E$ be the sum of $1-\operatorname{tr}_{\mathbf2}U_p/2$ over the $6V$ plaquettes of a single history. For all $|m|\le1/2592$, removing pairs with either history satisfying
$$
 E\le \frac{6V\,2^{-21}}{1+4\beta}
$$
changes the sum of the absolute errors in the two original signed Ward products by at most $2^{-3V}$ in original signed vacuum units. If each restricted history is divided by its own signed vacuum, the same bound holds at threshold $6V\,2^{-30}/(1+4\beta)$. It holds for every bounded joint October observation of modulus at most one with the unconditional normalization. At period 36 the error is at most $2^{-5\,038\,848}$.

For the pure Wilson partition $Z_g$ the one-link density in its staple coordinate $w$ is proportional to $e^{zw}\sqrt{1-w^2}$, $z=\beta r$, with $r\le6$ the staple length. Integration by parts gives
$$
3\mathbb E w=z\mathbb E(1-w^2)\le 2z(1-\mathbb E w).
$$
The six incident face costs have sum $6-rw$. Summing over links and dividing by four gives $-\partial_\beta\log Z_g\ge6V/(1+4\beta)$. Integrating the inequality between $\beta$ and $\beta+(1+4\beta)(1/u-1)/4$ yields, for $0<u\le1$,
$$
\Pr_g\{E\le6Vu/(1+4\beta)\}
 \le \exp[-(3V/2)(\log(1/u)-1+u)] .
$$
For the two raw Ward kernels, the pointwise cofactor bound in original vacuum units costs at most $2^{28}N^6\,2^{26V}$ against product pure Wilson probability. This follows from the Wilson row norm $\sqrt{(4+m)^2+4}$ and the original thermal lower bound $Z_N\ge(1+m)^{6V}Z_g$. A union bound for the two histories and substitution of the two displayed thresholds give the claimed errors. The same absolute estimate survives extension by the normalized October kernels followed by a measurable observation. [Full constant calculation and independent review](reviews/small_action_exclusion_scope.md) · [Earlier fixed-width asymptotic shell for the two sign parts](absolute_weight.md)

## Action under the vacuum and the squared Ward quantities at the physical couplings

Fix the exterior of one link and a nonnegative insertion on that link. For the physical vacuum at $m\ge0$ the degree in the quaternion is at most four. The squared real two-history Ward kernel has degree at most ten on each link throughout the signed mass cap. After averaging the transverse axis, write $p(w)\ge0$ for the resulting polynomial. The three- or six-node Gaussian rule for $e^{zw}\sqrt{1-w^2}\,dw$ integrates both $p$ and $(1-w)p$ exactly. Their integral ratio is at least one minus the largest Gaussian node. Equality is attained in this polynomial class by the square of the cardinal polynomial at that node. [Degree and exact conditional integration](plaquette_packing.md)

The largest node of order $n$ is the maximum of the ratio of the integrals of $wQ(w)^2$ and $Q(w)^2$ against this same density over real nonzero polynomials of degree less than $n$. Indeed the Gaussian rule computes both integrals, and the maximizing cardinal polynomial attains the largest node. Each fixed ratio is nondecreasing in $z$ by the variance identity. Thus the conditional mean of $6-rw$ is at least six times one minus the largest node at $z=6\beta$. The largest node there is nonnegative, by the constant-polynomial trial. Summing the link inequality gives the same lower bound per plaquette, including for one history under a joint nonnegative insertion.

The following integers are strict lower endpoints, in millionths, for one minus the largest node. Each upper endpoint is obtained by adding one to the table entry. At each $N$, $\beta=4\log N$.

| $N$ | Stiffness | Pure Wilson | Positive vacuum | Squared Ward kernel |
|---:|:---|---:|---:|---:|
| 36 | $\beta$ | 17389 | 7724 | 4253 |
| 39 | $\beta$ | 17010 | 7556 | 4161 |
| 42 | $\beta$ | 16674 | 7406 | 4078 |
| 36 | $2\beta$ | 8707 | 3868 | 2130 |
| 39 | $2\beta$ | 8517 | 3783 | 2083 |
| 42 | $2\beta$ | 8349 | 3708 | 2042 |

For the verification, the $k$th moment of $w$ before normalization is
$$
 2^{-k}\sum_{\substack{0\le j\le k\\\mathrm{binomial\ expansion}}}
 \binom{k}{j}\left[I_{|k-2j|}(z)-
  \frac{I_{|k-2j+2|}(z)+I_{|k-2j-2|}(z)}2\right].
$$
This is the Fourier integral of $\cos^k\theta(1-\cos2\theta)e^{z\cos\theta}/\pi$ on $[0,\pi]$. Normalize by the zeroth moment and expand $(1-w)^k$ to get its moments. For a trial lower endpoint $a$, the principal minors of the integral of $(1-w-a)(1-w)^{i+j}$ are strictly positive through order $n$. At the upper endpoint the order-$n$ determinant is negative. These tests enclose the least node for $1-w$. [384-bit directed Arb replay](check_physical_action_nodes.py)

For example at periods $36,39,42$, under the probability with density proportional to the **square of either complete signed kernel** times both original Wilson weights,
$$
 \Pr\{E_1/(6V)\le 1/1000\}\le e^{-6V\beta/1000}=N^{-3V/125},
$$
where $E_1$ is the first history's action. Tilt only its stiffness from $\beta$ to $2\beta$. Throughout this interval its mean price per face exceeds $2/1000$ by the last column. Exponential Markov gives the displayed inequality, and the same calculation applies to the other history. The positive vacuum obeys the same bound at threshold $2/1000$, since its doubled-stiffness column exceeds $3/1000$. The two original signed means still require their own sign margins. [Uniform all-period polynomial and absolute-insertion estimates](reviews/small_action_exclusion_scope.md)
