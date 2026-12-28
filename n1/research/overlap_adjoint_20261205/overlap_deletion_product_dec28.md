# Summing the relative curvature coefficient to the physical scale

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **f9433a47e12cd92df7b35e210f1693d0f94c918f**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Paths (1)](overlap_deletion_paths_dec28.md)
  **3308648c375533967c902e642faf16c92fb9cc40**.
* [Wave (1)](overlap_deletion_wave_dec28.md)
  **fd21d7e773e1489b33df07043e00ae9acc23fa50**.
* [Transfer (1)–(3)](overlap_deletion_transfer_dec28.md)
  **8ac2cac9cc46c2b6be766239893841e35dd7e1c5**.
* [Stationary history (1)](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Common (1)–(4) and §3](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(5) and §4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Regular (1)–(2)](overlap_channel_regular_dec27.md)
  **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
* [Breaking (1)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Coefficients (1)–(2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.


## 1. The weight in the sum

Use the increasing orders of Common and Coefficients.
At step $s+1\to s$ the ratio is $L_{s+1}=L(J_{s+1})$,
the reference increment
$\ell_s=x_{s+1}-x_s=11\log L_{s+1}/(3\pi^2)$.
Keep the fitted inverse coupling $\beta_s$, including
the collar convention of Step. At fixed terminal
reference $x$,
$$
 \left|
  \sum_{\substack{i\le s<t\\\mathrm{steps}}}
         \frac{\log L_{s+1}}{\beta_{s+1}}
       -\frac{\pi^2}{3}\log(x_t/x_i)
 \right|\le C_x\qquad(0\le i\le t\le N).                           \tag{1}
$$
Indeed by Stationary history (1), Common §3
and Step §4,
$$
   \beta_s\ge x_s/2,\qquad
   \left|\beta_s-\frac9{11}x_s\right|
     \le C\left(1+x+(\log x_s)^{1/100}
                       +\frac{x_s}{(1+\log x_s)^{30}}\right).
$$
The identity of the central slope is
$x+(3/\pi^2)\log M_{0,s}=(9x_s+2x)/11$.
The bounded shift at the bare end changes only
the constant. The sum of errors on replacing
$1/\beta_{s+1}$ by $11/(9x_{s+1})$ is bounded
after multiplication by $\log L_{s+1}$.
Use right sums of the decreasing functions
$(1+x+(\log v)^{1/100})/v^2$ and
$1/(v(1+\log v)^{30})$, both integrable at
infinity. For the remaining sum use
$$
  0\le \log(x_{s+1}/x_s)-\frac{\ell_s}{x_{s+1}}
       \le \frac{\ell_s^2}{x_s^2} .
$$
By Step (3), $\ell_s\le C x_s^{1/4}$ and
$\ell_s$ is bounded below by a positive
constant. Hence the errors sum uniformly.
This proves (1) without requiring the sum
of the unweighted coupling changes to converge.

## 2. Choice of the ratios

Keep all the pre-ratio bounds of the cited
notes. Increase $L(j)$ in the divisibility
order of Common §1 so that on every step
of constant index $j$ one has
$$
 \left|b_{F,s}-b_{X,s}+\frac{2}{\pi^2}\log L(j)\right|
      \le \frac{1}{1+j}\log L(j).                                  \tag{2}
$$
This uses only the constant **before** the
ratio of Paths (1). All the bounds used on
a homogeneous part of Transfer (1) involving
the norm or reading in Transfer (2) can be
required to give a combined factor below
$1/8$ after division by $L(j)$ as detailed
in §3. These choices are finite at every
index. Determine the weights next, choosing
the ramp of Step (1) with all increases
by a factor two except possibly a final
one. All fixed-ratio constants in the finitely
many local comparisons, including endpoints
and the number of ramp steps at that index,
are permitted in the delays of Step (3)
and Regular (2). Include these costs at
the coarser side of any change. Use the
cube growth of Common §1 on successive
plateaus and the cutoff selection of
Coefficients (1). No such requirement
restricts the arbitrary final extension
of a plateau after choosing its residue.

For a fixed starting level $i$, consider
the product of the actual linear operations
of Transfer, applied from $N$ to $i$,
including the factors $L_{s+1}^{1/2}$
there. In the proper rotation channel and
the norms of Transfer (1) we prove
$$
 \boxed{\displaystyle
    \|T_i\cdots T_{N-1}D\|_{*,i}
            \le C_{\epsilon,i}\,
                         x_N^{-2/3+\epsilon}\|D\|_{*,N}
                  \qquad(\epsilon>0).}                            \tag{3}
$$
The raw cost convention of that note applies
on the first step. In this product the wave
and the initial stationary history depend on
the original cutoff and period.

## 3. A constant interval

Take any maximal interval $[l,r]$ of constant
index $j$ and weight, restricted to $[i,N]$.
Let $\lambda_s,D_s,P_s$ be the comparison
multiplier, representative and direct reading
of Transfer. Use the local clover start if
needed at $r$. Uniformly on this interval
$$
      |\lambda_s-1|\le C'_j S_s^{1/32}/x_s\le1/4,
      \qquad |P_sD_s|\ge1/2
$$
by Regular (1), Transfer (2) and delay. For
an incoming array $A_{s+1}$ carry out the
recursion
$$
       A_s=\lambda_s^{-1}T_s A_{s+1},\qquad
       a_s^{\rm read}=\frac{P_s A_s}{P_sD_s},
       \qquad R_s=A_s-a_s^{\rm read}D_s .
$$
Here the superscript distinguishes the scalar
reading from the lattice spacing. The
remainder has zero direct reading. Write
$\eta_s=1/(x_s S_s^{1/2})$. Applying Transfer
(1)–(3) gives
$$
 \begin{aligned}
 |a_s^{\rm read}-a_{s+1}^{\rm read}|+\|R_s\|_{*,s}
 &\le C_j\eta_s |a_{s+1}^{\rm read}|
                    +(C_j/L)\|R_{s+1}\|_{*,s+1} .
 \end{aligned}                                                     \tag{4}
$$
Indeed subtract $a_{s+1}^{\rm read}D_s$ first.
The coefficient of the resulting difference
costs at most $2\|P_s\|$ times its norm, and
its remainder costs at most
$1+2\|P_s\|\|D_s\|_{*,s}$ times that norm.
These constants precede $L$ by Transfer.
This is the combined factor mentioned in §2.

The sum norm of the two coordinates grows
by at most $1+C_j\eta_s$ per step. The
initial and final conversions cost $C_j$
on the interval. Therefore
$$
 \|T_l\cdots T_{r-1}\|
   \le C_j
       \exp\left(\sum_{\substack{l\le s<r\\\mathrm{steps}}}
                         C_j\eta_s\right)
       \prod_{s=l}^{r-1}|\lambda_s| .                              \tag{5}
$$
The operator norm is between the corresponding
starred units. In particular an unrestricted
incoming difference at a reset costs only
the indicated constant. One needs neither
a small relative error on that difference
nor a positive lower bound on its projection.


## 4. The logarithm

Take logs on the scalar product in (5). By
$|\lambda_s-1|\le1/4$ the absolute difference
from the sum of the real parts of
$\lambda_s-1$ is bounded by the sum of
$2|\lambda_s-1|^2$. The sum over all such
steps is finite uniformly by Step (3) and
Regular (2), since the summands are bounded
by $C x_s^{-3/2}$. Wave (1) gives
$$
 \begin{aligned}
 \sum_{\substack{l\le s<r\\\mathrm{steps}}}\Re(\lambda_s-1)
  &=\sum_{\substack{l\le s<r\\\mathrm{steps}}}
        \frac{\Re(b_{F,s}-b_{X,s})}{\beta_{s+1}}
      +\frac{w_l^{\rm pole}-w_r^{\rm pole}}2
      +\sum_{\substack{l\le s<r\\\mathrm{steps}}}\rho_s .
 \end{aligned}                                                     \tag{6}
$$
On each interval the endpoint term is
bounded by $C'_j(S_l^{1/32}/x_l+S_r^{1/32}/x_r)$.
The wave errors cost at most $\eta_s$ per
step by Wave (1). The sum of $(1+C_j)\eta_s$
over all steps in (5)–(6) is finite,
since after delay
$$
               (1+C_j)\eta_s\le 1/(x_s(1+\log x_s)^2) .
$$

For steps between the constant intervals
use the second bound of Transfer (1).
The total number of indices met through
$N$ is at most $C(1+\log\log x_N)$ by
the cube growth. Per index the log costs
of all conversions in (5), all endpoint
terms in (6), all steps across the ramp
and index changes, and the omitted terms
$(\log L_{s+1})/\beta_{s+1}$ of (1)
are bounded by a constant fixed before
delay. Indeed there are at most the ramp
length plus two breaks for this index.
We may require this whole bound at each
such index to be at most
$C(1+\log\log x_N)^{1/10}$ by Step (3).
This is a requirement on a **single**
index at its entrance, since $x_N$ is
no smaller. Hence the combined log cost
is at most $C(1+\log\log x_N)^{11/10}$.
For any $\delta>0$ this is bounded by
$C_\delta+\delta\log x_N$.

Use (2) in (6). For each fixed $\delta>0$
the indices before $1/(1+j)\le\delta$
operate on a finite initial interval
independent of $N$. Their total error is
bounded, while on the later ones the
absolute error sums to at most $\delta$
times the positive sum in (1). Thus the
logarithm of the bound for the product
from $N$ down to $i$ is at most
$$
 C_{\delta,i}+\delta\log x_N+
       \left(-\frac{2}{\pi^2}+\delta\right)
                    \frac{\pi^2}{3}\log(x_N/x_i).
$$
Choose $\delta(1+\pi^2/3)<\epsilon$. This
proves (3). In particular the difference
between the stationary gauge slope and the
fitted slope is essential in (1). The
exponent in (3) uses the adjoint Majorana
contribution to the latter.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
