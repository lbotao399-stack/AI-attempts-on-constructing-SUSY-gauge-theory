# The actual retained constant term at every width

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C15, C17 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [pressure (1)–(2)](overlap_joint_pressure_dec24.md) and
[cells (1)](overlap_joint_cells_dec24.md) through
**867927f49cfe103ae1219dfec74c92a0e7420a36**.
Keep all equal sides $N=32\cdot3^i$, $i\ge j$.
Here $0\le m\le e^{-b_0\beta}$ unless otherwise specified.

## 1. The quadratic and the constant term

For every retained width $h=3^k$, $1\le k\le i$, use
[the chiral quadratic (1)](overlap_quartic_chiral_flow_dec16.md)
at the **actual** $D_m$. Keep its notation
$$
 \begin{aligned}
 n_h&=12V/h^4,\qquad Q=Q_h,\qquad
 c_h=(1-h^{-1})/2,\quad s_h=(1+h^{-1})/2,\\
 x_h&=2/(h+1),\quad \alpha_h=1/(hc_h),\qquad
 L_h=D_m+\alpha_h Q^T Q,\\
 T_h&=c_h^{n_h/2}\operatorname{Pf}(C L_h),\qquad
 p_h=T_h/s_h^{n_h/2},\qquad Z_h=\int p_h\,d\mu_\beta .
 \end{aligned}
$$
Subscripts $h\ge3$ denote widths, whereas $m<1$ denotes
the mass of the original vacuum. $T_h$ is the body, the
constant in the retained fermions. On $p_h>0$ the whole
density at given fine links after integrating the preceding
fermions is
$$
 T_h\exp\left(\frac1{2s_h}\chi_k^T C A_h\chi_k\right),
 \qquad A_h=(1+\alpha_h)(1-\alpha_h Q L_h^{-1}Q^T).
$$
This is direct completion with the original positive sign.
For $p_h=0$ the whole polynomial without independent earlier
insertions is zero by the common kernel argument there.
Earlier fine insertions must be transported separately.

For $m>0$ put $R=D_m^{-1}-1$. The donor circle gives
$$
 \operatorname{Re}R=\frac m{1-m}R^\dagger R,\qquad
       A_h^{-1}=1+x_h Q R Q^T,\qquad
       p_m=p_h|\det A_h|^{1/2}.
$$
For the first equality multiply on either side by
$D_m^\dagger,D_m$ and use
$\operatorname{Re}D_m-D_m^\dagger D_m=m(1-m)(1-D^\dagger D)$.
For the second use $1+\alpha_h=s_h/c_h$ and rectangular
inverse interchange. The determinant follows by integrating
$\chi_k$ or by taking determinants in the same calculation.
Compress the first equality and multiply by $A_h^\dagger,A_h$.
With $\operatorname{Re}$ the Hermitian part one obtains
$$
 \boxed{\displaystyle
 \operatorname{Re} A_h-A_h^\dagger A_h
  =\frac{m x_h}{1-m}(RQ^T A_h)^\dagger(RQ^T A_h)
  \ \ge\ \frac m{(1-m)x_h}(1-A_h)^\dagger(1-A_h).}                  \tag{1}
$$
At zero on $p_h>0$ use the original equality
$\operatorname{Re} A_h=A_h^\dagger A_h$ of chiral quadratic (2),
including when $p_m=0$. In particular at all these masses
$\|2A_h-1\|\le1$ and $\|A_h\|\le1$.

## 2. Loss in one physical step

When $3h\le N/32$ write $Q_{3h}=U Q_h$ with the actual
intervening tree map. Set $t=x_{3h}/x_h\le2/5$,
$B=(1-tU^T U)^{1/2}$ and
$$
                 F=1-B(1-A_h)B .
$$
For the last integration straight to the original vacuum
use $t=0$, $B=1$, $F=A_h$ and put $p_m$ in place of $p_{3h}$.
Then on $p_h>0$,
$$
 \boxed{\begin{aligned}
  p_{3h}/p_h&=|\det F|^{1/2}\le1,\\
  4\log(p_h/p_{3h})
      &\ge(1-t)\operatorname{Tr}(1-A_h^\dagger A_h)
       \ge(1-t)\|1-A_h\|_{\rm HS}^2 .
 \end{aligned}}                                                       \tag{2}
$$
Here $\|\cdot\|_{\rm HS}$ is the Hilbert–Schmidt norm and a
vanishing numerator in the first line gives an infinite
log in the second. For $m>0$ use the two inverses above
to write the squared ratio as the absolute determinant of
$A_h+tU^T U(1-A_h)$ by rectangular determinant interchange.
This matrix is similar to $F$ by $B$. At zero take continuity
on $p_h>0$, recovering also [depth §2](overlap_chiral_depth_dec16.md),
blob **6f2d707a0dd06b04feb98c45fcf0c5998c332be8**.
A zero of $p_h$ persists at the next width by the common
kernel, so $p_m\le p_{3h}\le p_h$ holds everywhere.

Indeed
$$
  1-F^\dagger F
    = B(1-A_h^\dagger A_h)B+
       B(1-A_h)^\dagger(1-B^2)(1-A_h)B .
$$
Both terms are positive. Use $-\log y\ge1-y$ on the
squared singular values, $B^2\ge1-t$ and (1) to get (2).
In particular the log price controls the deviation of
the *whole* running quadratic from identity. The assertion
does not require a fourfold degeneracy for nonzero mass.

## 3. Summable scalar terms in the same integration

In the units of one original fine site one has
$$
 \boxed{\displaystyle
 0\le V^{-1}\log(Z_h/Z_m)
 \le C\min\left\{
  \frac1N+\frac{\sqrt{1+\log h}}{h^2},\
  \ell^C\beta^{-3-3\epsilon}+\frac{\ell}{h^4}
             \right\}.}                                              \tag{3}
$$
In fact let $p_m^{[n_h]}$ omit the smallest $n_h$
complex singular slots in $|\det D_m|^{1/2}$. At most
$n_h$ singular values of $L_h$ can exceed one. In
decreasing order those after the first $n_h$ are
bounded by the corresponding values of $D_m$ shifted
back $n_h$ slots, by the rank inequality. The first
$n_h$ cost at most $1+\alpha_h$ each, canceled by the
factor $(c_h/s_h)^{n_h/2}$. Thus $p_h\le p_m^{[n_h]}$.
Apply [every deletion (1)](overlap_frequency_sources_dec20.md),
blob **43a99246a0988bb531be50de848e9075ce837745**,
with $V/r=h^4/12$ and $\beta\le N$. This gives the first
upper bound and includes exact kernels.

For the second use $s=1/h_*$ and $F_s$ of pressure §1.
For each singular value $x$ of $D$,
$$
 \tfrac14\log(m^2+(1-m^2)x^2)
      \le f_s(x)+3m^2/(4s^2),\qquad f_s(x)\ge\tfrac12\log s-3/8 .
$$
Use $\log y/4\le f_s(\sqrt y)$, monotonicity, and the
derivative bound in the squared argument. The omission
therefore costs at most $C n_h\ell$ in the log relative
to $F_s$ in addition to $C V m^2/s^2$. Integrate using
pressure (1). The exponential mass absorbs the last term.

Here is one implementation directly on the image measures.
At $k\ge1$ divide the actual pushed density by
$s_h^{n_h/2} Z_h$. Its body integrates to one in gauge
Haar. One more exact normalized kernel and Haar
pushforward gives the next such density times
$$
       \frac{s_{3h}^{n_{3h}/2} Z_{3h}}{s_h^{n_h/2} Z_h}.
$$
For the final integral the numerator is $Z_m$. These are
scalar identities for the full density and every source
transported linearly along with it. The log of the
$Z$-factor has one sign, so its total absolute cost from
any $h$ through the final integral is exactly $\log(Z_h/Z_m)$.
The total absolute log cost from the $s$-factors is bounded
by $C V/h^4$ by the ternary geometric series. This gives
a uniform tail after division by $V$, including at $m=0$.
The first entry into the chart at width three uses
$s_3^{n_3/2}Z_3$, whose log differs from $\log Z_m$
by at most $C V$. There is no change of the original
normalization. Transporting the same scalar on the inserted
and empty density leaves precisely the ratios in
[fibers (1)](overlap_joint_fibers_dec24.md) at the masses
there. Using (3) as a bound on *unscaled* coefficient
ratios would reintroduce an extensive exponential.

## 4. What the vacuum itself sees

By Jensen on $p_m>0$ and (2), at all the masses here
$$
 \boxed{\displaystyle
  \frac{3}{20}
  \sum_{\substack{h'\ge h,\ h'\le N/32\\\mathrm{ternary\ widths}}}
                \mathbb E_m\operatorname{Tr}(1-A_{h'}^\dagger A_{h'})
       \le\mathbb E_m\log(p_h/p_m)\le\log(Z_h/Z_m).}                \tag{4}
$$
At zero the last inequality retains the full shifted
integral on the right, even if $\mathbb P_m$ misses part
of its support. This direction needs no absolute continuity
of the body with respect to the vacuum.

For $e^{-B\beta}\le m\le e^{-b_0\beta}$ we have a
second estimate, now in units of one **retained** slot,
$$
 \boxed{\displaystyle
    n_h^{-1}\mathbb E_m\log(p_h/p_m)
      \le C\left(\frac1{hm}+\frac1{h^2m^2}\right)
                                  \ell\beta^{-\epsilon/8}.}         \tag{5}
$$
Indeed $X=x_h Q R Q^T$ gives
$$
 \log(p_h/p_m)
  =\tfrac14\operatorname{Tr}\log[(1+X)^\dagger(1+X)]
  \le\tfrac14\left(2x_h m/(1-m)+x_h^2\right)\|R Q^T\|_{\rm HS}^2 .
$$
Use $\log y\le y-1$ and §1. By cells (1) on the individual
columns of $Q^T$,
$m^2\mathbb E_m\|R Q^T\|_{\rm HS}^2
\le C n_h(\ell\beta^{-\epsilon/8}+m^2)$.
This proves (5). For $a/\sqrt\ell\le m\le a$ summing the
right side over **all** $ah\ge\sigma>0$ costs at most
$C_\sigma\ell^2\beta^{-\epsilon/8}$, including arbitrarily
large physical volumes. By (2) this also bounds the sum
of the corresponding normalized quadratic defects and
squared Hilbert–Schmidt deviations. These are expectations
in the original vacuum. The log of the integrated ratio
is on the other side of Jensen. At fixed physical rank the
latter comparison is instead supplied by [terminal (2)](overlap_joint_terminal_dec24.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
