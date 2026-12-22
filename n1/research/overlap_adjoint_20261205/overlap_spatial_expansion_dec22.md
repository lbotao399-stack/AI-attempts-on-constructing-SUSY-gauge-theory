# Two degree bounds for the original overlap determinant

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec**.

Use [the local filter (1)–(7)](overlap_spatial_filter_dec22.md).
Here $W$ is held fixed and $X,Y$ have axial separation at least
$d\ge\beta\ell^2/4$. The bounds below retain the entire thermal
spin structure. We approximate the unnormalized density $p_m$
relative to $\mathbb P_{\rm g}$. The second degree bound will
prevent a full $\log N$ per transmitted slot at large distances.

## 1. An exact finite linearization of a polynomial tail

Use $k=\lfloor d/200\rfloor$ and $L=1-H^2/64$ from filter (4).
Group the sign series into consecutive strings of $k$ terms.
Put $J=\lceil V^2\rceil$ and for $1\le n\le J$ put
$$
 P_n=\frac{1-m}{16}H
             \sum_{\substack{0\le i<k\\{\rm powers}}}c_{nk+i}L^i,
 \qquad
 M_J=M_0+\sum_{\substack{1\le n\le J\\{\rm strings}}}
                                      P_n L^{nk} .
$$
Indeed $M=(1+m)\Gamma/2+(1-m)\mathrm{sign}(H)/2$.
Then $\|P_n\|\le C$ and $\|M-M_J\|\le C e^{-c k J}$.
Take $\theta=1/512$, $B=e^{\theta k} L^k$ and
$A_n=e^{-n\theta k}P_n$. On one physical copy followed
by $J$ auxiliary copies take a matrix $\mathcal A$ with
the following nonzero blocks (besides the physical block,
indices start at one):
$$
 \begin{array}{c|c}
  (0,0)& M_0 Q_c\\
  (0,n)& A_n\\
  (1,0)&-B Q_c\\
  (n,n)&1\quad(n\ge1)\\
  (n,n-1)&-B\quad(n\ge2).
 \end{array}                                                        \tag{1}
$$
The triangular part has determinant one. Substituting successive
auxiliary columns $B^n Q_c v$ for a physical vector $v$ gives
$$
                        \det\mathcal A=\det(M_J Q_c).
$$
Every block has site range at most $3k$ and depends at most on
links within $4k$ of the column. The off-diagonal blocks involving
auxiliaries have norm at most $Ce^{-ck}$, with the stronger
$Ce^{-c n k}$ on $(0,n)$. The dimension $J$ does not multiply
the operator norm of the shift on the auxiliary chain.

## 2. Polynomial weights on entries

Use a fixed sufficiently large $C_1$ and integer
$r=\lceil C_1\ell/\omega\rceil$. Assign each site $v$, on every
copy, the bin
$$
 j(v)=\left\lfloor\frac{\min(d,\mathrm{dist}_{\rm axis}(v,X))}{r}
                                                    \right\rfloor .
$$
The distance uses the axial endpoints of links of $X$.
Assume both sets nonempty. Write $\delta=|j(v)-j(u)|$ for a
row at $v$, column at $u$. In $\mathcal A-1$ distinguish
the following entries and multiply each by the indicated factor:
$$
 \begin{array}{c|c|c}
  &\text{type}&\text{factor}\\ \hline
  (0,0),\ \delta\le\lceil\beta^8\rceil&\text{short}&z^{1+\delta}\\
  (0,0),\ \delta>\lceil\beta^8\rceil&\text{long}&w^{1+\delta}\\
  \text{involving an auxiliary}&\text{auxiliary}&w^k .
 \end{array}                                                        \tag{2}
$$
Restore the identity and take the determinant $F(z,w)$.
In particular $F(1,1)=\det(M_J Q_c)$.
Take a sufficiently small fixed $\gamma>0$ and write
$D_* = a+V(1+\log T)/T$, with $T=\beta^6$. On $\mathcal G$,
$$
       \sup_{|z|,|w|\le e^\gamma} |F(z,w)|
                                      \le \exp(C Vs).               \tag{3}
$$
Indeed in the physical block each fixed signed difference
$j(v)-j(u)$ is a trace-norm contraction as a mask. It is a
Fourier coefficient of diagonal unitary conjugation. The
three differences $0,\pm1$ therefore cost $CVs$ by filter (7).
For $\delta\ge2$ one has
$(\delta-1)r\le\mathrm{dist}(v,u)$ and
$1+\delta\le3\,\mathrm{dist}(v,u)/r$. By filter (7), after
the weight the absolute row and column sums of these more
distant entries are bounded by
$C\omega^{-C}e^{-c\omega r}\le s$ by increasing $C_1$.
Their trace norm costs $CVs$. With $|w|\le e^\gamma$
the auxiliary shift blocks still cost $Ce^{-c k}$ and the
first row costs $Ce^{-c n k}$ on $(0,n)$, decreasing $c>0$.
Eliminate the lower triangular part again. The series of the
resulting corrections to the physical block is bounded by
$Ce^{-ck}$ in operator norm. Take its trace-norm bound by
multiplying by $12V$. Finally
$|\det(1+E)|\le\exp\|E\|_1$ gives (3).

At $d\ge\beta^{12}$ there is a second estimate, valid on
all admitted pairs:
$$
      \sup_{|w|\le e^\gamma} |F(1,w)|^{1/2}
                    \le 2|\det Q_c|^{1/2}p_{e^{-T}} .               \tag{4}
$$
After eliminating the auxiliary blocks and multiplying on the
right by $Q_c^{-1}$, the difference from $M$ has norm at most
$$
      C e^{-ck}+C\omega^{-C} e^{-c\omega r\beta^8}
                                                \le e^{-3T}.
$$
The long entry bound follows from the very same absolute
row and column sums starting at $\delta>\lceil\beta^8\rceil$.
The short entries are unchanged. For the increasing singular
values use the [circle identity](overlap_thermal_descent_dec20.md)
$\sigma_j(D_v)^2=v^2+(1-v^2)\sigma_j(D)^2$. Since
$m\le e^{-T}$ eventually, each perturbed singular value is at
most $\sigma_j(D_m)+e^{-3T}\le(1+e^{-2T})\sigma_j(D_{e^{-T}})$.
Also $V e^{-2T}\to0$. Take the product and its square root.
No estimate of an individual inverse at $m$ enters (4).

## 3. Passing through the one-power integral

For sufficiently large fixed $C_2$, set
$$
 K=\lceil C_2 Vs\ell\rceil,\qquad
 K'=\begin{cases}
 K&d<\beta^{12},\\
 \lceil C_2 D_*\rceil&d\ge\beta^{12}.
 \end{cases}
$$
Let $F_*$ be the sum of the coefficients of $F$ of $z$-degree
at most $K$ and $w$-degree at most $K'$, evaluated at $(1,1)$.
Define
$$
 p_*=\mathbf1_{\mathcal G}\frac{|F_*|^{1/2}}{|\det Q_c|^{1/2}} .
$$
Uniformly in the separated partition, with expectation over
**all** links under normalized pure gauge,
$$
 \boxed{\displaystyle
    \frac{Z_{\rm g}}{Z_m}\mathbb E_{\rm g}|p_m-p_*|
                                            \le e^{-c D_*}.}        \tag{5}
$$
For the polynomial truncation use first the tail in $w$ with
$z=1$, then the tail in $z$ among the retained coefficients
in $w$. Thus (4) can be used before changing $z$. For the
second tail, Cauchy on the two circles of radius $e^\gamma$
and (3) bound the sum of moduli by $C e^{CVs-\gamma K}$.
At $d<\beta^{12}$ the first tail obeys the same estimate by
(3) in one variable. For the absolute square roots use
$||u|^{1/2}-|v|^{1/2}|\le|u-v|^{1/2}$. On $\mathcal G$,
(3) bounds the absolute truncation error but we also need to
pay the divisor. In the spectral theorem at a real slot $x$,
$$
  \frac{\sqrt{x^2+\omega^2 f(x)^2}}{\max(|x|,\beta^{-1})}
 \le\begin{cases}
     \exp(C f(x))&|x|\ge\omega,\\
     2\beta&|x|<\omega.
    \end{cases}
$$
In the lower band $f(x)\ge1/8$.
Thus filter (5), the product restriction and the spectral
sum in filter §3 give
$$
   \mathbf1_{\mathcal G}|\det Q_c|^{-1/2}
             \le e^{C Vs\ell} C_m(\beta^{-1}).
$$
Here $C_m(u)$ is the half product floored at $u$ of
[corner pressure (1)](overlap_corner_pressure_dec19.md).
That estimate at power one gives
$\mathbb E_{\rm g} C_m(\beta^{-1})\le e^{CVs} Z_m/Z_{\rm g}$.
The resulting total cost for either use of (3), after division,
is at most $e^{-cK}Z_m/Z_{\rm g}$ for $C_2$ large.
At $d\ge\beta^{12}$, for the first tail use (4) and Cauchy
in $w$. After taking the square root, $|\det Q_c|^{1/2}$
cancels completely. By filter (1) the cost in units $Z_m/Z_{\rm g}$
is at most
$C\exp(-\gamma K'/2+C D_*)\le e^{-cK'}$.
This is where the improved mass estimate is needed.

For the finite end of (4) of the filter, the determinant of
$M_J$ differs from that of $M$ by at most
$12V\,C e^{-c k J}(1+C e^{-c k J})^{12V-1}$ by multilinearity.
Use (1) of the filter to pay $Z_{\rm g}/Z_m$ here.
The loss from dropping $\mathcal G^c$ is its actual
$\mathbb P_m$ probability. We have $D_*=o(Vs)$ and
$Vs=o(V\beta^{-1-1/440})$. This proves (5).

The absolute value and square root in $p_*$ are taken only
**after** summing the retained complex coefficients. In particular
this is an estimate for the original one-power integral, with
no positivity assumption on the truncated determinant.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
