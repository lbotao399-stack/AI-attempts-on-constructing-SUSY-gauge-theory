# Two measured ends in the same positive sea

OpenAI Codex, 2027-01-01. D01.2. Use [reset](reset.md)
and [seastop](seastop.md). We adapt
[the lower matching §§2–4](../../research/overlap_adjoint_20261205/overlap_window_product_dec28.md),
[the joined bound §§1–2](../../research/overlap_adjoint_20261205/overlap_window_joined_dec28.md)
and [the mass sum §§1–3](../../research/mass_gap_d01_vanishing_sea_mass_20261229/columns.md).
With the notation of sea §1, $B=B_{s,N}$ is the
**actual** centered column of the second integration.
For sufficiently large candidates there is a comparison
$T$ respecting chirality and the paired structures,
with, for each chiral coordinate $l$ at the fixed stop,
\[
 \|B\|^2\le a P_N,\qquad \|T\|^2\le C a(1+N)^{-\delta},
 \qquad [P_{m,s}(l(B-T))]_m\le P_N L^{-u/4}.                      \tag{1}
\]
The first two inequalities are deterministic and
$\delta>0$ is fixed on the plateau. The last holds
on $0\le m\le a\rho$ with the original complete output.

## 1. Matching a single index

Take reset (1)–(2). Start $E_N=0$ and for $j$ down to $u$
put
\[
 Y_j=U_j+\mathcal L_j(T_j)E_{j+1},\quad
 D_j=1+P_jY_j,\quad V_j=D_j^{-1}T_j,\quad
                       E_j=D_j^{-1} Q_jY_j .
\]
All spin matrices multiply from the left, with identity
on colour. These are deterministic constants on the
unmarked integrated array and do not depend on later
samples. For a whole raw input the step with $A_j$
moves it outside the substitution by occupied §2,
for **any** remaining ket. Thus the upper product
of $V$ has one-index reading $X_j+E_j$ on the
reference. A raw summand of an error which is instead
integrated uses its own third list of reset §2.
This distinction also applies beside a second index.

For $u$ large, $P_j E_j=0$, $\|E_j\|\le K/y_j$
and $\|D_j-1\|\le C_{L,h}/y_{j+1}$. Indeed take $K$
above four times the constant for $Q_jU_j$, then
use the half contraction of reset (1) and inverse
bound two by induction. On a Weyl block a paired
$2$ by $2$ matrix $G$ has
$(1+G)^*(1+G)=(1+2\phi(G)+\|G\|^2)1$.
In particular by the vanishing leakage of reset (1)
\[
          \log\|D_j^{-1}\|=-\delta_j/\beta_{j+1}
                                    +o(1/y_{j+1}).                 \tag{2}
\]
Using only a fixed leakage constant here would
not control the error against the chosen $K$.

For $r=\lfloor u/2\rfloor$ continue the upper
product with the original matrices. Its single
mark is $H_j X_j+F_j$, where $H_u=1,F_u=E_u$,
\[
 F_j=Q_j\mathcal L_j(A_j)F_{j+1},\qquad
 H_j=H_{j+1}+P_j\mathcal L_j(A_j)F_{j+1}.
\]
The scalar spin action of $A_j$ permits this exact
motion of $H_{j+1}$. Thus $\|F_j\|\le K y_u^{-1}
L^{-3(u-j)/4}$ and $\|H_j-1\|\le C/y_u$.
Use $M_u=H_r^{-1}$ and set
\[
                      T=B_{s,u}M_u V_u\cdots V_{N-1}.
\]
The single mark of the signed difference on $[r,u]$
is $(1-M_u H_j)X_j-M_u F_j$. Both parts cost
$C\omega_j$ for $\omega_j=L^{-3(u-j)/4}$,
since $1-M_u H_j=M_u(H_r-H_j)$.

## 2. Norms before sampling

For $s\le t\le N$ the cell norm and passiveproduct
(1) give $\|B_{s,t}\|^2\le C a_t(1+t)^p$ for some
$p\ge0$. Indeed $b_X$ is bounded at fixed ratio,
the wave difference telescopes and its remainder
is summable by passive (4) and
$\sum_j(y_j S_{y_j}^{1/2})^{-1}<\infty$.
The finitely many early steps use their true bounds.
For the $V$ product use (2) and cellrow (4)
along with the same wave identity on $[u,N]$.
The accumulated gain in the squared norm relative
to $L^{-(N-u)}$ is at least
\[
 c\sum_{j=u}^{N-1}(\log L)/y_{j+1}-C
        \ \ge\ \gamma\log((1+N)/(1+u))-C .
\]
The uniform error in (2) uses less than half
the positive coefficient after increasing $u$.
Take the bound separately before maximizing over
the two blocks. Since $\|M_u\|\le2$, choose
$0<\theta<\gamma/(p+\gamma)$ in sea (1), so
$\delta=\gamma-\theta(p+\gamma)>0$. This proves
the norm bounds in (1).

## 3. When the marks join

Take the two free chiral indices independently on
the original or comparison product to $u$. Retain
the full mass series of seastop at radius $2\rho$.
Let $S_j(i)$ be the one-index cost at mass degree
zero, $U_j(i)$ its positive mass orders and $D_j'$
the cost of one occurrence carrying both indices
at all orders. In this section $U_j(i)$ has a
different meaning from reset (2). For the latter
joined cost fix the first position and sum over
the second. Write $W_j=\max_i(S_j(i)+U_j(i))$,
$\eta=1/32$, $H_j'=P_N\rho a_j$ for the pure
increments. With $p'\le P_N$ the linear and
joint estimates are
\[
 \begin{split}
 U_j(i)&\le L^\eta U_{j+1}(i)+p'H_{j+1}' W_{j+1},\\
 D_j'&\le (L^{-1+\eta}+p'H_{j+1}') D_{j+1}'
                                    +p'W_{j+1}^2 .                 \tag{3}
 \end{split}
\]
They start at zero on the separate bare letters.

Indeed the odd gain on the one-index term is
independent of the mass degree by parity. Moving
a whole raw term through the actual transfer is
exact also on arbitrary mass terms. With both
indices even a scalar with free colours is kept
on its original support. Its cost without the
two measured multipliers is $C_J$ by the first
sensitivity bound of inherited, taking the
six directions at once, with later errors from
higher sensitivities and the density vanishing
by delay. No zero scalar or gain on a Hessian
is used here. The second read adds a bounded
number of cover blocks at its own position.
For the endpoint probabilities $w(y,x)$ one has
$\sum_x w(y,x)=1$, $\sum_y w(y,x)=L^{-4}$
by the last digit partition. Thus the actual
two-index linear count on $c\ge0$ is bounded by
\[
 \sup_y \sum_{y',x,x'} L^3 w(y,x)w(y',x')c(x,x')
          \le L^{-1}\sup_x\sum_{x'}c(x,x').
\]
This includes the diagonal and the common
assignment of guards. The fixed-ratio matrices
are bounded on the intact step, including resets.
Take $L$ large enough for the pre-ratio constants
and then delay for the small errors. In profiles
(3) choose one or two designated input occurrences
at cost at most $k^2$ at arity $k$. The remaining
factors are pure hits, with geometric ratio
$p_0 H_{j+1}'<1/2$ by seastop (4). This proves
(3) for the absolute joint sum with the pure
numbers outside.

Absorb the small terms into exponents $2\eta$
and $-1+2\eta$. Above $u$, $S_j(i)\le C$ by
§1. Dividing the first bound by $a_j$ gives
ratio $L^{-1+2\eta}$, hence $U_j(i)\le P_N\rho a_j$,
$D_j'\le P_N$. At $u$ take the signed difference
in each index including the conjugate change
on the paired index and both changes on a joined
occurrence. This bounded operation gives the
zero-order singleton bound of §1. On $[r,u]$
divide the two estimates by $\rho a_j\omega_j$
and $\omega_j$ respectively. Both multipliers
are at most $L^{-1+2\eta+3/4}<1$, with polynomial
forcing since $\omega_{j+1}\le1$. Thus
$W_j\le C\omega_j$ and $D'_j\le P_N\omega_j$.
Below $r$ send the remaining raw alternative
through the whole step. Now $W_j$ costs
$C\omega_r L^{2\eta(r-j)}$ and this weight is
at most one. Dividing the last bound by that
weight gives ratio $L^{-1}$. Consequently
\[
 W_s+D'_s\le P_N L^{-3(u-r)/4+2\eta(r-s)}
                                \le P_N L^{-u/4}.
\]
At the stop one needs two singleton occurrences
or one joined occurrence. Evaluate on $l,\bar l J_{\rm spin}$
with the chirality sign and fixed $\xi_s$. This
is precisely the last reading in (1), by the
raw substitution and sea §3. Use seastop (5)–(6)
for the remaining evaluation and its single
denominator. Positivity now permits an arbitrary
bounded multiplier on this integrand. It was
essential to make the signed cancellation before
using positivity.
