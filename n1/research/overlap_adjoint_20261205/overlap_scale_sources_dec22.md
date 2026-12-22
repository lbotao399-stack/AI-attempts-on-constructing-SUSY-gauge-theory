# Counting singular values and mass insertions at physical resolution

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c74f7919453ea491c2e0432fc31a4f865dfb2f6d**.

Keep the thermal adjoint Majorana law, mass, gauge product and
parameters of [physical pressure (1)–(2)](overlap_scale_pressure_dec22.md)
at **e80f71648ca297f936fec00b4300d052e8b9d7df**. In particular
$V=N^4$, $\beta/\log N$ lies in a compact positive interval,
$\ell=1+\log\beta$, $\kappa=1/100000$. For fixed $\delta>0$ put
$$
 B=V\ell^2\beta^{-2-\kappa},\qquad
 n_\delta(F)=\#\{j:\sigma_j(F)\le N^{-\delta}\}.
$$
Count complex singular slots in increasing order, including zeros.

## 1. Two counts in the same source integral

Use the [source maps of (8)](overlap_common_sources_dec22.md)
from $r$ complex slots into the fine space, $0\le r\le12V$,
$\|Y_i\|\le B_0$ with $B_0\ge1$ fixed. Put
$D'=D+Y_1Y_2^\dagger$ and $p'=|\det D'|^{1/2}$.
For all sufficiently large $N$ and $z\ge0$,
$$
 \boxed{\displaystyle
 \int\sup_{Y_1,Y_2}
  \left[p'\mathbf1_{\{
      \max(n_\delta(D),n_\delta(D'))>
           C_{\delta,B_0}(r+(B+z)/\beta)\}}\right]d\mu_\beta
                                         \le e^{-z}Z_0 .}             \tag{1}
$$
The same estimate on $D$ holds with $p'$ replaced by the supremum
of the original mixed unit-row readings through degree $r$, with
arbitrary gauge spectators bounded by one. In particular at $r$ of
order at most $B/\beta$ and $z=B$, the remaining count per site is
at most $C\ell^2\beta^{-3-\kappa}=o(\beta^{-3})$.

Indeed set $x_j(F)=\log^+(1/\sigma_j(F))$ with $+\infty$
at zero. For $t\ge1$ use the two surpluses
$$
 \begin{aligned}
 S_t(D')&=\sum_{j\ {\rm complex\ slots}}(x_j(D')-t)_+,\\
 S_t^{[r]}(D)&=\sum_{\substack{r<j\le12V\\{\rm complex\ slots}}}
                                          (x_j(D)-t)_+ .
 \end{aligned}
$$
Then simultaneously for all these updates
$$
 p'\exp\left(\tfrac12\max(S_t(D'),S_t^{[r]}(D))\right)
      \le(1+B_0^2)^{r/2}e^{rt/2}p_{e^{-t}} .                         \tag{2}
$$
Assign the left side zero at $p'=0$. To see this, use
$\sigma_j(D')\le\sigma_{j+r}(D)$ for $j\le12V-r$ by rank
interlacing, bounding the last $r$ updated slots by $1+B_0^2$.
For the first surplus first floor the updated slots at $e^{-t}$.
For the second first use the unfloored interlacing product, then
floor the remaining original slots. In both cases use
$$
 \max(e^{-t},\sigma_j(D))\le
 \sigma_j(D_{e^{-t}})
     =\sqrt{e^{-2t}+(1-e^{-2t})\sigma_j(D)^2}
$$
and restore the missing $r$ massive slots. This proves (2) even
when $p_0=0$ but $p'>0$. For measurability in (1), the set where the count exceeds
a fixed threshold is closed relative to the admitted field space
times the compact set of maps. Indeed the ordered singular values
are continuous and the count uses a weak upper bound. The product
of its indicator with the nonnegative continuous weight is upper
semicontinuous, as is its maximum over the compact map set.
For surplus exceptions with strict thresholds and positive weight
one can instead take a countable dense set of maps, since on that
open set the updated slots and the retained original slots are
positive. This also applies to strict deviations of continuous
capped readings and trimmed readings with all retained slots
positive.

With $t=(\delta/2)\log N$ the maximum in (2) is at least
$t\max(n_\delta(D'),n_\delta(D)-r)$. Integrate (2) on the indicated
exception, taking the supremum **inside** the integral. Its log
cost relative to $Z_0$, for count threshold $L\ge r$, is at most
$$
      C_\delta B+\tfrac r2\log(1+B_0^2)+rt/2-t(L-r)/2 .
$$
Here we used physical pressure (2) at $\delta/2$. This gives (1).
By [mixed words (5)](overlap_sewing_words_dec20.md), at even $r$
the supremum is the half product deleting the first $r$ slots of
$D$. It is attained by a norm-one-or-less update raising those
slots to one, including exact zeros. At odd $r$ use the preceding
even degree. The same proof permits all the blocking contacts.

In particular, take $b=N/32$, $c_b=(1-b^{-1})/2$ and the original
transported coisometry $Q_b$. For
$r=12\cdot32^4$, $Y_1=Y_2=(bc_b)^{-1/2}Q_b^T$, we have the genuine
top density $T_b=c_b^{r/2}p'$. Its integral is at least
$2^{-r/2}Z_0$ by [terminal spectral probability](terminal_spectral_probability.md).
Thus (1) bounds the probability of the same event by $e^{-z}$
under the original normalized top law since $2c_b\le1$.
It counts singular values of both **fine** operators. It does not
give a lower bound for a singular value of the terminal operator.

## 2. The massive law, including vacuum-null sectors

For $0<m\le N^{-\delta}$ the full probability
$d\mathbb P_m=p_m\,d\mu_\beta/Z_m$ satisfies
$$
 \boxed{\displaystyle
    \log\mathbb E_m
      \exp\left(\tfrac{\delta\log N}{8}n_\delta(D)\right)
                                     \le C_\delta B .}              \tag{3}
$$
Indeed set $m'=N^{-\delta/2}$. Every counted slot costs at least
$m'/(\sqrt2 N^{-\delta})$ in the ratio of singular values
at $m'$ and $m$, and the others cost at least one. Take the half
power on every slot. Then use $Z_m\ge Z_0$ and physical pressure
(2) for $m'$. At $m=0$ the result follows by dominated convergence
at each finite cutoff.

For the original quartet count $J$ of
[coefficient laws §1](overlap_coefficient_laws_dec13.md), each
quartet of squared singular value $v$ is marked independently
given the field with probability $r_m(v)=m^2(1-v)/(v+m^2(1-v))$.
Zeros are marked with certainty. With $P_{2j}$ the coefficient
of $m^{2j}$ in $Z_m$,
$$
 \boxed{\begin{aligned}
 \log\mathbb E_m N^{\delta J}
       &=\log(Z_{m N^{\delta/2}}/Z_m)\le C_\delta B,\\
 \frac{m}{2}\partial_m\log Z_m=\mathbb E_m J
       &=\tfrac14\mathbb E_m
          \sum_{j\ {\rm complex\ slots}}r_m(\sigma_j(D)^2)
                                  \le C_\delta B/\beta,\\
 \frac{1}{Z_0}
    \sum_{\substack{L\le j\le3V\\{\rm mass\ marks}}}
             m^{2j}P_{2j}
       &\le \exp(C_\delta B-\delta L\log N)\quad(L\ge0).
 \end{aligned}}                                                       \tag{4}
$$
Use the exact nonnegative coefficient expansion for the first
line, logarithmic differentiation and Jensen for the second,
and the same expansion at $m N^{\delta/2}$ for the third.
Conditional Jensen gives the first bound also with $J$ replaced
by its conditional mean. The second line is a bound on the
ordinary uniform-mass response. It does not estimate the bounded
mark under a finite-rank terminal perturbation.

Even (1) at fixed rank admits a single exceptionally small
quartet. The cutoff-independent terminal normalization demanded
in C14 and the joint estimates in C18 remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
