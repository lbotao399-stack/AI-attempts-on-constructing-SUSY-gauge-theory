# Individual ordered ratios with a shared Gaussian

Here is a strengthening of the unmarked input N (10.25)–(10.27)
on the selected data of [guards](guards.md). It spends part of
the jump decay to absorb arbitrary endpoint congestion and retains
the full chosen window exponent $c$ per error factor. Components
use the one physical covariance of (5).

## 1. Coefficients

Expand the shift of the full real precision before taking any
marginal. Keep $E=AC-I$ in its given order. The exponents
of A/components 122–163 and A/spin_gaussian 165–205 are
$$
 \begin{aligned}
 \phi_i&=-\beta g(A\bar a+j)_i^t Z_i,\\
 \phi_\gamma&=(\lambda/2)(-1)^n
 Z_{i_0}^t E_{i_0i_1}\cdots E_{i_{n-1}i_n}A_{i_ni_{n+1}}Z_{i_{n+1}},
 \qquad n\ge1.
 \end{aligned}
$$
Here $j$ is the affine vector. Count every intermediate position,
including repetitions. With $s_\gamma=\sum_{k=0}^n d_L(i_k,i_{k+1})$
take
$$
 a_i=C_L S e^{-cb},\qquad
 a_\gamma=C_L^{n+1}(n+1)^6e^{-cnb-\nu s_\gamma}.                     \tag{7}
$$
Choose $c,\nu>0$ at the simultaneous bounds for $E$, residual
and $A$, omitting the window exponent for $A$. The coefficient
derivatives divided by $W^k$ satisfy (7) for $0\le k\le6$ by
the product rule and $|\lambda|\le3$. $W$ controls the complete
reads, including numerical paths. With anchor at the start
one may take $C_L(1+(n+1)b)^2$. This polynomial for differentiated
factors fits the same summation below.

Use full color coefficients, one label per ordered position
list as on N p. 126. If individual color paths are separate labels,
take $l\ge1$ bounding the number of linear alternatives and
$l^{n+1}$ bounding the number of paths per position list,
e.g. $l=27$ for three-color block contractions. This counts labels
in the actual expansion and excludes repeated copies of the very
same optional factor.

## 2. Budget per endpoint

Let $K_0\ge1$ dominate $l\sup_i\sum_j e^{-\nu d_L(i,j)/2}$
and its column version. These are finite uniformly in period by
four-dimensional volume growth at fixed $L$ including link
multiplicity. Let $K\ge1$ dominate $\|C\|$ and set
$$
 \rho=(256 K K_0)^{-1},\qquad
 \omega_i=\rho,\quad
 \omega_\gamma=\rho^{n+1} e^{-\nu s_\gamma/2}.
$$
For any endpoint $i$ summing its weights over possible labels,
counting ends with multiplicity, costs at most
$$
 K_0\rho+2\sum_{m\ge2}(K_0\rho)^m
 \le (64 K)^{-1}.                                                   \tag{8}
$$
Sum from each specified end over all remaining positions, allowing
coincidences. A repeated endpoint needs both counts. After delay
$a_\gamma\le\omega_\gamma$ uniformly since $(n+1)^6\le64^n$.
Use the same convention for a linear label.

Let $Y$ be any finite set of distinct selected ratio labels,
$P_\gamma=1+\sum_{\rm ends}|Z_i|^2$. Then
$$
 |e^{\phi_\gamma}-1|\le(a_\gamma/\omega_\gamma)
                                       e^{2\omega_\gamma P_\gamma}.
$$
Indeed $|\phi_\gamma|\le a_\gamma P_\gamma$ and $u\le e^u$.
After $j=1,\ldots,6$ derivatives at fixed $Z$ the same estimate
holds with $C_{L,j} W^j$ in front. At held $U_H$ on its protections
use $C_{L,j}(SW)^j$ instead by (5) and the smooth log chart.
Each exponential derivative with $r$ blocks costs at most
$C_{L,j}(SW)^j(a_\gamma P_\gamma)^r e^{a_\gamma P_\gamma}$
and $u^r\le r! e^u$ suffices. No constants from this argument
are needed on unstruck labels.

On the real joint Gaussian after returning the held arguments,
write $M$ for the diagonal matrix of the accumulated endpoint
weights on each scalar coordinate. By (8),
$16\|\Sigma^{1/2}M\Sigma^{1/2}\|\le1/2$ and
$\operatorname{tr} M\le6\sum_Y\omega_\gamma$. Diagonalization
and $-\log(1-x)\le2x$ through $1/2$ give
$$
 \mathbb E e^{8Z^tMZ}
   =\det(I-16\Sigma^{1/2} M\Sigma^{1/2})^{-1/2}
   \le\exp(192 K\sum_Y\omega_\gamma).
$$
The distance from one leaves room for local domination.
Consequently, on $G$ of [score](score.md),
$$
 \left\|1_G\partial^j\prod_{\gamma\in Y}(e^{\phi_\gamma}-1)\right\|_4
 \le C_{L,j}(1+|Y|)^j(SW)^j
       \prod_Y\left[e^{(2+48K)\omega_\gamma}
                           a_\gamma/\omega_\gamma\right].          \tag{9}
$$
Take $C_{L,0}=1$. Drop $S^j$ with fixed noise. The complex
modulus conversion is separate and paid once.
The selection in (8) precedes positive relaxations of the gas.
A second independent replica gets its own integration variables.

At an output site in the support there are at most
$C_L(1+(n+1)b)^4$ possible starts by N p. 127. The remaining
jump weights sum to at most $K_0^{n+1}$ per start. The cover
cost is at most $e^{a_{\rm out} C(n+1)}$. The additional
per-label exponential in (9) is uniformly bounded. The sum of
individual bracketed weights at a hit is therefore at most
$$
 C_{L,a_{\rm out}}(1+b)^4(1+S)e^{-cb}.                              \tag{10}
$$
Use $\sum_{n\ge1}(n+1)^{10}D_L^{n+1}e^{-cnb}$ with
$D_L e^{-cb}\le1/2$. Fixed length or direction polynomials on
struck labels increase polynomial powers. The same chosen $c$
as (7) survives even for winding chains.

## 3. An estimate at prescribed held values

One can bound the **ratios alone** before returning $H$ to
the Gaussian. In the real comparison law condition on the
protected $Z_H$ determined by the fixed Haar arguments.
For $R=I\setminus H$ use
$$
 m_R=C_{RH}C_{HH}^{-1}Z_H,\qquad
 \Sigma_{R|H}=(C_{RR}-C_{RH}C_{HH}^{-1}C_{HR})/\alpha\le2K I_R .
$$
The principal compression $C_{HH}$ inherits the gap and exponential
row sums. Conjugating as in [guards](guards.md) gives an
absolute row sum bound on its inverse. Thus
$\|m_R\|_\infty\le C_L S$ independently of $h$. Differentiate
first at the prescribed arguments, then set $Z_R=m_R+\xi_R$ in
the estimate, $\xi_H=0$. Each endpoint, differentiated through
six or unchanged, costs $C_L(1+S+|\xi_i|)$ after extracting
direction weights. In (9) replace $a_i$ by $C_L(1+S)a_i$,
$a_\gamma$ for a quadratic by $C_L(1+S)^2 a_\gamma$, and
omit the outside $S^j$. Inequality (8) is unchanged after the
extra delay for $a\le\omega$. The conditional hit (10) now has
$(1+S)^2$ in place of $(1+S)$. The Schur mean is only used in
the bound. It can be nonlocal and supplies no new stencil.
A large held argument can have conditional probability one.
Tail payments use the restored joint law.
