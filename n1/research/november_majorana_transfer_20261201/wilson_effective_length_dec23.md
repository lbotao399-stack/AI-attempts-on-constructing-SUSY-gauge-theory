# Finite Wilson sign comparison throughout the mass search

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18, B08.5 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [original thermal action](wilson_effective_target_dec23.md),
[upper (1)](wilson_effective_odd_dec23.md) and
[lower (1)–(6)](wilson_effective_transition_dec23.md)
through **83c12b3e4dcaa4564d4bed02ff78c748c5361be5**.

## 1. Length and parity bound

For all sufficiently large integers $N$, simultaneously for
$4\le\beta\le N$ and $|m|\le1/2592$, take
$$
 L_*(N)=\left\lceil\exp(4N^{26N})\right\rceil .
$$
For the spatial transfer with the actual thermal seam on
its transverse slice,
$$
 \boxed{\displaystyle
      \frac{\lambda_{\rm o}}{\lambda}
          \le \exp\left[-\frac{N^{20}}{2 L_*(N)}\right].}            \tag{1}
$$
Indeed in upper (1) use $b=20$. In its (3) we start with
$d_0=N^{80}$. As long as $\log d_r\le N^2$,
$$
 \log(2+N^3d_r)\le2N^2,\qquad
 d_{r+1}\le N^{12}d_r
$$
for large $N$, absorbing the fixed multiplicative constant
and the ceiling. Then $\log d_r\le(80+24N)\log N<N^2$
through $2N$ by induction. In particular
$d_{2N}\le N^{25N}$ eventually. The factors in its last
estimate cost at most $\exp[N^{26N}]$, including all
coefficients and the overlap count. More explicitly, the
enlargements are bounded by the sum of $2N+1$ radii each
at most $N^{80+24N}$. Any fixed multiplicative constant
times this sum is below $N^{25N}$ for sufficiently large
$N$. The logarithm of the resulting coloring factor is
bounded by $C N\log N$, and $C N d_0 + N^{25N} + C N\log N
\le N^{26N}$ eventually. Its length condition
is fulfilled at $L_1=L_*(N)$.

If $q=\lambda_{\rm o}/\lambda\ge1/2$, take the two polynomials
from lower §3 and average lower (6) over the identical
translation interval as upper (1). At this single length
$$
     e^{-C N^4}q^{L_*(N)-2}
       \le e^{-N^{20}}+e^{N^{26N}}/\sqrt{L_*(N)}
       \le 2e^{-N^{20}} .
$$
Taking logarithms proves (1). For $q<1/2$ it holds directly
for large $N$. In particular the proof never multiplied
an unspecified error in a limiting translation average by
a growing transverse constant.

For every $L_1\ge L_*(N)$, in the original physical normalization,
$$
 \boxed{\begin{aligned}
 0\le1-Z_1/Z_2
   &\le \exp\left[-\frac{N^{20}}3\frac{L_1}{L_*(N)}\right],\\
 0\le Z_2/Z_1-1
   &\le \exp\left[-\frac{N^{20}}4\frac{L_1}{L_*(N)}\right].
 \end{aligned}}                                                      \tag{2}
$$
In fact $Z_2-Z_1$ is twice the odd trace, so the first
left side is bounded by
$2(\operatorname{Tr}T/\lambda)q^{L_1-1}$. Use lower (1)
and (1) above. For the second divide the first difference
by $Z_1/Z_2$ and absorb the factor at most two. No separation
between distinct even eigenvalues was used.

## 2. Applied to the physical cylinder

For example take $N=36\cdot3^{6j}$, $a=(36\cdot3^{5j})^{-1}$,
$\beta=4\log N$ and
$$
                L_1=N\left\lceil L_*(N)/N\right\rceil .
$$
This is a single prescription without a choice of eigenvectors,
a search over masses or a volume-first limit. All three
short physical periods equal $3^j$. It gives the sign input
of [the thermal target §2](wilson_radial_target_dec23.md)
also in the previously unquantified critical interval on these
cylinders. More generally, whenever [cylinder transport (1)](wilson_cylinder_transport_dec22.md)
is the only length test beyond the lattice size, shape and
divisibility conditions there, (2) supplies that comparison
at this threshold. The static and source estimates keep all
their other hypotheses.

The estimate is ineffective at $L_1=N$. In particular it
does not prove the Ward numerator sign, identify a critical
mass or imply $Z_2/Z_1\le2$ on cubes. The exponent in (1)
goes to zero even in units of a reciprocal short period.
It provides no positive physical mass gap. The earlier
[fixed-period argument](wilson_cylinder_parity_dec22.md)
still has a wider mass range at fixed transverse size.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
