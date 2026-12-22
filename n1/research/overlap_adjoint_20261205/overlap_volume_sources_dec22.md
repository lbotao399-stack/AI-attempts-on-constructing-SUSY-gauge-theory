# The massless top coefficient and a stronger spectral moment with all sources

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **f1d2229aea608c31401b9824261b5773cb3241a9**.

## 1. Original denominator

Use [the physical one-power integral (1)–(5)](overlap_volume_sewing_dec22.md).
Keep $p_m=|\det D_m|^{1/2}$, $D_m=m+(1-m)D$, the original
smooth interacting gauge measure $d\mu_\beta$, $Z_m=\int p_m d\mu_\beta$
and $0\le m\le1$. The spin is antiperiodic only in time. Keep the
original chirality and Majorana orientation. With $N=32\cdot3^i$, $V=N^4$,
$A=N^3$ and $\beta/\log N$ in a compact positive interval, put
$$
          a=A(\log\beta/\beta)^{6/7}
                    [1+(6/7)\log(\beta/\log\beta)] .
$$
Write $p_m^{[r]}$ for the half product deleting the $r$ smallest
complex singular slots. For $t\ge1$, $1\le r\le12V$,
$$
 \boxed{\begin{aligned}
 0\le\log(Z_{e^{-t}}/Z_0)&\le C[a+V(1+\log t)/t],\\
 0\le\log\frac{\int p_m^{[r]}d\mu_\beta}{Z_m}
 &\le C\left[a+\min\{rN(1+\log N),
                   \sqrt{Vr(1+\log(2+V/r))}\}\right] .
 \end{aligned}}                                                       \tag{1}
$$
At $t\ge C_1N(1+\log N)$ the first upper bound is $C a$ alone.

Indeed at $m=e^{-t}$ fix a time diameter. By translation the
level bound (2) of the one-power integral at $\rho=\mathbb P_m$
holds there. Retain halves with $L_X\le L$ and slice cost
$S_X\le C_0 N(1+\log N)$ of
[source determinant (1)–(2)](overlap_sewing_sources_dec20.md)
**f25dcbca9485329410ad826bbc2fdaa471738a68**. With large fixed
$L,C_0$ at least half the full integral survives by Markov.
At $t\ge C_1 N(1+\log N)$ with sufficiently large $C_1$ after
$C_0$, on this set
$$
 \log(p_{XX,m}/p_{XX,0})\le1,\qquad
                    \|\Lambda(W_{X,m}-W_{X,0})\|_1\le1 .
$$
This uses the slice bound alone and the multiplier
$\Lambda(v)=(1+|v|)^{1/8}$. Hence (4) of the one-power integral
holds on the same halves at zero mass with enlarged constants.
The symbols $P_X$ are mass independent. At each common $\xi$
use the measure $\nu_\xi$ at mass $m$ there, restricted to
the retained halves. The determinant upper bound at $m$ and
averaged lower bound at zero on this **same** probability give
$$
 \tfrac12 e^{-6\beta V} Z_m
      \le e^{C a}\int \nu_\xi(1)^2\,d\xi,\qquad
         e^{-6\beta V} Z_0
      \ge e^{-1-C a}\int \nu_\xi(1)^2\,d\xi .
$$
The second inequality includes both factors of $e^{-1/2}$
from the two self weights. Empty fibers contribute zero.
Cancel to prove the stronger bound. For smaller $t$ apply
[frequency mass (1)](overlap_frequency_mass_dec20.md), since
$A\le C V(1+\log t)/t$ on that range. The second line follows
from $p_m^{[r]}\le e^{rt/2}p_{\max(m,e^{-t})}$ by the overlap
circle and the two choices of $t$ in
[previous endpoint (1)](overlap_sewing_endpoint_dec20.md)
**f81a64670fad5dcce7248fcccf5620a72b114b11**.

## 2. All positive shifts of the terminal type and arbitrary complex columns

For arbitrary maps $Y_1,Y_2$ from $r$ slots to the full fine
space with norms at most a fixed $B\ge1$, put
$D'=D+Y_1Y_2^\dagger$, $p'=|\det D'|^{1/2}$. Use
$\overline B'$ of source determinant (3)–(4), the mean over
all time diameters of the sum of absolute singular logarithms
of the augmented matrix $\mathcal M_y$. For $0\le r\le N^2$,
$0\le\lambda<1/2$,
$$
 \boxed{\displaystyle
 \frac1{Z_0}\int\sup_{Y_1,Y_2}[p'e^{\lambda\overline B'}]\,d\mu_\beta
     \le\exp[C_{\lambda,B}(a+rN(1+\log N))].}                       \tag{2}
$$
Assign zero to the bracket at $p'=0$. This convention concerns
the updated matrix. A vacuum zero with $p'>0$ contributes in
full.

Here are the steps applying source determinant §§3–4 at the new
cost. Use $m=e^{-C_1N(1+\log N)}$, $s=C_0N(1+\log N)$
and total slice cost $S=S_X+S_Y$. Write $l_y$ for the
conditional mean of $L_X+L_Y$ given the links and $\bar l$
for its time average. Equation (2) of the one-power integral
gives $\log\mathbb E_m e^{c a\bar l}\le C_c a$ for every
fixed $c>0$ by exponential tilting, since $a/A\to0$.
For $\alpha=C_2 a$ large its damped inequality in §3 gives
$$
 \int\sqrt{p_{XX,m}p_{YY,m}}\,e^{-\alpha l_y}\,d\mu_\beta\le Z_m
$$
by conditional Jensen and integration of the gauge split.
The geometric mean $G$ of these integrands has integral
at most $Z_m$ by Hölder. On $S\le s$ the positive singular
log sum for the upper block $Z^{-1}R$ at mass zero costs
$C H l_y$, where $H=A(\log\beta/\beta)^{6/7}$ is the budget of that proof. The remaining
rank at most $2r$ adds $C_B r(N+s)$ by interlacing, using
the slice bound as in source determinant (5). Cancel by
the full augmented determinant at each diameter as in (6)
there and take geometric means:
$$
 p'e^{\overline B'/2}\le
       G \exp[C_B r(N+s)+(\alpha+C H)\bar l],\qquad
 p'\le(1+B^2)^{r/2}m^{-r/2}p_m .
$$
Both right sides hold before taking the supremum. Use powers
$2\lambda,1-2\lambda$, then Hölder, the $\bar l$ estimate and
(1). On $S>s$ the coarse integrated bound there is
$\exp[C V(1+\log N)-c A s/2]\le e^{-V}$ by increasing $C_0$,
since $r/A\le1/N$. This proves (2) in the original normalization.
Compact column balls and the continuity through $p'=0$ from
source determinant §3 give measurable suprema.

At fixed terminal rank $r=12\cdot32^4$ take $b=N/32$,
$c_b=(1-b^{-1})/2$ and
$Y_1=Y_2=(bc_b)^{-1/2}Q_b^T$ for the original transported
coisometry. The [top word](terminal_normalization_equivalence.md)
is $T_b=c_b^{r/2}p'$. Since $rN(1+\log N)/a\to0$,
$$
 \boxed{\displaystyle
 -\tfrac r2\log2\le
 \log\frac{\int T_b\,d\mu_\beta}{Z_0}
 \le\log\frac{\int T_b e^{\lambda\overline B'}d\mu_\beta}{Z_0}
 \le C_{\lambda,r} a.}                                              \tag{3}
$$
The lower bound is [terminal spectral probability](terminal_spectral_probability.md).
In particular the full fixed-resolution algebra, with all its
blocking contacts and bounded gauge spectators, has the same
upper log cost up to an additive rank constant. Relative to
the previous endpoint, the ratio of the two displayed cost
functions is
$$
   (\log\beta/\beta)^{3/28}
     \frac{1+(6/7)\log(\beta/\log\beta)}
          {1+(3/4)\log(\beta/\log\beta)}\longrightarrow0 .
$$

## 3. A stronger integrability conclusion

Take $0\le q<8/7$ and $p=0$, or $q=8/7$ and $p>52/21$.
Use the weight on absolute singular logarithms and its scale
$$
 \Phi(x)=x^{4/3}\frac{(1+\log(1+x))^q}
                 {(1+\log(1+\log(1+x)))^p},\quad
 w=A(1+\log N)^{-3q/4}(1+\log(1+\log N))^{3p/4}.
$$
In particular **$q=1,p=0$ is included**. Keep
$H_\Phi(D')=V^{-1}\sum_{j\ {\rm complex\ slots}}
 \Phi(|\log\sigma_j(D')|)$ at invertible matrices and $h_\Phi(0)$,
the integral against the twelve free slots in previous endpoint
§2. For every fixed $\epsilon>0$ and $rN(1+\log N)/w\to0$,
$$
 \boxed{\displaystyle
 \frac1{Z_0}\int\sup_{Y_1,Y_2}
     [p'e^{\lambda\overline B'}
             \mathbf1_{\{|H_\Phi(D')-h_\Phi(0)|>\epsilon\}}]\,d\mu_\beta
                                      \le e^{-c_\epsilon w}.}        \tag{4}
$$
Keep the same zero convention and fixed $B,\lambda$ as in (2).
Indeed $r\le N^2$ eventually and
$$
 \frac a w\le
 C(1+\log N)^{3q/4-6/7}
          (1+\log(1+\log N))^{13/7-3p/4}\longrightarrow0,\qquad
 \limsup_{N\to\infty}\frac{\Phi(cw)}V\le C_{p,q} c^{4/3}
                    \quad(0<c\le1\text{ fixed}).
$$
The second bound uses $A^{4/3}=V$ and
$\log(cw)/\log N\to3$. The old common cost at $q=1,p=0$
divided by $w$ diverges.

For clarity, set $x_j=\log^+(1/\sigma_j(D'))$ and
$M=a+rN(1+\log N)+z$ for $z\ge0$. On dyadic $s$ from one
through the first $s\ge C_1N(1+\log N)$ use
$$
 p'\exp[\tfrac12\sum_{j\ {\rm complex\ slots}}(x_j-s)_+]
                   \le (1+B^2)^{r/2} e^{rs/2} p_{e^{-s}} .
$$
This is flooring followed by rank interlacing. Thus by (1)
and Markov before the supremum, outside updates of integrated
supremum weight at most $e^{-z}Z_0$,
$$
 \sum_{j\ {\rm complex\ slots}}(x_j-s)_+
       \le C_B[M+V(1+\log s)/s]\quad(s\ge1),\qquad
 \max_j x_j\le C_B M .
$$
For the maximum use the stronger $C a$ at the last test and
$N(1+\log N)\le C a$. Counting at $v$ by twice the sum
at $s=v/2$ divided by $v$ and integrating against $\Phi'(v)$
as in previous endpoint (6) gives, at sufficiently large $u$,
$$
  \frac1V\sum_{\substack{j\ {\rm complex\ slots}\\ x_j>u}}\Phi(x_j)
       \le C_{B,p,q}\left[\Phi(M)/V+
                         u^{-2/3}(1+\log u)^{1+q}\right].
$$
The argument only needs eventual bounds
$7/6\le v\Phi'(v)/\Phi(v)\le2$, which hold here by
logarithmic differentiation. Take $z=cw$, first $u$ large
and then $c$ small. The truncated continuous test has bounded
variation and the rank addition costs $C_{u,B,p,q}r/V$ in
its mean. For the remaining fixed tolerance apply previous
endpoint §3, the closed-word estimate for the unperturbed
truncation and the same face integral
$(1+B^2)^{r/2}\exp(CV-c_{\epsilon,u}\beta V/2)$.
This proves (4) at zero tilt. At positive tilt interpolate with
(2) at any fixed $\lambda'\in(\lambda,1/2)$ as there. The
positive exponent in (2) divided by $w$ tends to zero.

For even $r$ the same exception at zero tilt holds for the
supremum of all mixed unit-row words through degree $r$ with
the first $r$ slots deleted from the test on $D$. Use
[mixed words (5)](overlap_sewing_words_dec20.md): the supremum
is $p_0^{[r]}$, realized in (4) by lifting those $r$ singular
values to one. For the physical update of (3), the exception
also holds in the top probability by its lower bound, after
decreasing $c_\epsilon$. The normalization estimate (3) still
has $a\to\infty$. It gives neither bounded top-to-vacuum ratio
nor a uniform positive probability for a fixed terminal gap.
C14 and C18 remain open at that comparison.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
