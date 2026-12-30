# Scalar test by cancellation of mass coefficients

This section gives a criterion at **each field** before integration,
using the actual one-Majorana mass polynomial as input. It applies
both to [the improved test](lists.md) and to the unresolved scalar
integral in P/envelope (5). It does not bound either integral by
itself. We also show why the simplest absolute-square test necessarily
diverges even on the improved thresholds, in both parities.

## 1. Two choices of threshold

Use $K=6V$ and write $\mathfrak C(T)=\prod_{j=1}^K\max(\sigma_j,T_j)$
for positive decreasing thresholds. Put $B_r(T)=\prod_{j\le r}T_j$
with $B_0=1$. By the argument of (8),
$\mathfrak C(T)=\max_r B_r(T)H_r$. In (8) take $T_j=x j^{-5/2}$.
To reproduce the previous enlarged-row $E(b_0)$ **exactly**, take
$$
 T_j=\frac{b_0^2}{4}\frac{(j-1)^{2j-2}}{j^{2j}},\qquad 0^0=1.      \tag{12}
$$
These decrease by convexity of $y\log y$ with value zero at zero.
The products telescope. Once $T_1\le w$, the maximizing rank can be
chosen $\le l$ because every later singular value exceeds every
threshold. This holds eventually at every fixed multiple of the
original budget $\sqrt a\,\beta^{-1/60}$ and also in (8).
For $T_1>w$ one can set the thresholds after $l$ to zero to enforce
the truncation. Zero singular values are included throughout.

## 2. Recovering the scalar up to a fixed change of budget

For the signed polynomial $p(m)=\sum c_i m^i$ put
$$
 D_1(X)=\sum_{i,j:\ c_i c_j>0} c_i c_j
       X^{(i+j)/2}(1+X)^{K-(i+j)/2}
        =\prod_{j=1}^K(\sigma_j^2+X).
$$
This is P/degree (1b). Indeed $p(m)^2=\prod_j[\sigma_j^2+
(1-\sigma_j^2)m^2]$. Substitute $m^2=X/(1+X)$ and clear the
denominator. All occurring powers are integers by parity and the
polynomial identity holds even at $X=-1$. This square is an
algebraic operation **at fixed links**. The integrated measure
still has the same single-power normalization $z_h$.

For $q=1,2,4,\ldots$ compute $D_q(X)=\prod_j(\sigma_j^{2q}+X)$
by splitting $D_q(X)=E_q(X^2)+X O_q(X^2)$ and setting
$$
 D_{2q}(X)= E_q(-X)^2+X O_q(-X)^2 .                                \tag{13}
$$
This follows by multiplying $D_q(y)D_q(-y)=D_{2q}(-y^2)$.
The intermediate alternating convolutions cancel before taking
the nonnegative final coefficients. A zero of multiplicity $s$
at $X=0$ remains of that multiplicity.

Define the nonnegative scalar
$$
 A_q(T)=\left(\sum_{r=0}^{K}B_r(T)^{2q}[X^r]D_q(X)\right)^{1/(2q)} .
$$
Take the smallest dyadic $q\ge1$ with $2^{2q}\ge K$. Then
$$
 \boxed{\mathfrak C(T)\le A_q(T)\le
        (K+1)^{1/(2q)}\mathfrak C(2T)\le 3\mathfrak C(2T).}         \tag{14}
$$
In fact $[X^r]D_q$ is the sum of the $2q$-powers of the products
remaining after dropping $r$ slots. Its largest summand is $H_r^{2q}$,
and there are at most $K^r\le 2^{2qr}$ summands. This also proves
(14) for any larger integer $q$ using the product definition.
The last constant follows from $K+1\le2^{2q}+1\le3^{2q}$.
The operation uses $q=O(\log K)$ and only $O(\log\log K)$ rounds
of (13). No fractional power of a signed coefficient is needed.

For either family, uniform integral bounds for all fixed multiples
of the threshold are equivalent to the same bounds on $A_q$, on
any common events, with integration against $d\mu_B/z_h$. One can
also fix the budget without changing it by taking $q\ge K$, since
there are $2^K$ summands across all $r$ and then
$A_q(T)\le \sqrt2\,\mathfrak C(T)$. This is a criterion in the
**fieldwise** mass coefficients. Integrating them first and using
the coefficients of the partition integral would lose the identities.

## 3. A failure at the very first stage for the actual measure

For $q=1$ and $T_j=x j^{-5/2}$, $x=Aa\rho^2$ with fixed $A>0$,
$$
                 \frac{\int A_1(T)d\mu_B}{z_h}\longrightarrow\infty
                                                                    \tag{15}
$$
at fixed physical side in **every** class. On $s=h$, the term with
$r=h+k$ includes every omission of $k$ of the remaining $K-h$
slots after dropping the zeros. Each complementary product is at
least $H_h=c_h$, since all singular values are at most one. Thus
$$
 A_1(T)\ \ge\ B_{h+k}(T)\binom{K-h}{k}^{1/2}c_h .
$$
On $s>h$ the inequality holds because its right side is zero.
Choose $k=h+1$. The prefactor is bounded below by a positive
constant times $a^{2h+1}\rho^{4h+2} N^{2h+2}$, which diverges
for $\beta\asymp\log N$. Integrate, using $\int c_h=z_h>0$.
The same lower bound holds up to a constant on any events retaining
a fixed fraction of that law, in particular $G$. For (12) the same
proof uses $\beta^{-1/60}$ in place of $\rho$ and still diverges.
This failure concerns the full sum of squares of coordinate minors
with weights $B_r^2$, followed by the square root. It uses all $K$
slots. It does not apply to a truncation at $r\le l$ or to a sum
over low columns alone. It uses no
massive hyperbolic-cosine bound. Neither (15) nor the previous
majorant failure disproves the required physical integral.

Even at fixed $q>1$ there is no purely algebraic, dimension-independent
replacement for (14) at constant rescaling for arbitrary lists.
Take $K$ even and $\sigma_j=t$ for every $j$, in quartets, $0<t<1$,
and $T_j=t j^{-5/2}$. Then $A_q(T)\ge K^{1/(2q)} t^K$ from $r=1$
while $\mathfrak C(cT)/t^K=\prod_{j\ge1}\max(1,c j^{-5/2})$
once $K$ is sufficiently large for fixed $c$. This shows the
logarithmic order in (14) is necessary for that **general pointwise**
comparison (also if $q=o(\log K)$). The constant spectrum here is
an abstract paired list. We do not assert that it is attained by
admissible adjoint links.
