# An exact count pencil and controlled transport of the conditional counts

Use the sets $\mathcal I,\mathcal A$ of the prior protected-index note
`odds.md` (O1), fixed independently of the threshold. Write $T$ for either
set and $k=h,r$ respectively. Keep the original corrected gauge density
$d\mu_B$, one massless four-AP adjoint Majorana field, $V=N^4$ and
$n_*=6V$. There is no restriction on the number of extra zeros. Use
the actual width-three coisometry of the prior first-quartet note
`block.md` (B1)–(B3), on the same fine links, with $N$ divisible by
three. The two input directories on main
`2132234d97c878a75827fbc268fe8642d228f42d` are
`n1/research/overlap_adjoint_20261205` (A) and
`n1/research/overlap_d11_nonexact_center_flux_20261226` (F).

## 1. Exact reduction of both observables

At index $\nu=2\omega k$, $\omega=\pm1$, choose
$M=(1-\omega\Gamma)/2$ opposite the index, taking a fixed sign at
zero index. In this note $A$ as a matrix means
$$
 A=MDM|_{\operatorname{ran}M}=MD^\dagger DM|_{\operatorname{ran}M},
 \qquad 0\le A\le I .
$$
This compression is only a calculation of the full Majorana product.
For Hermitian $X$ let $N_X(z)$ count eigenvalues through $z$ in
**complex** multiplicity. For $0<y<1$ put $z=y^2$. Then
$$
 n(y)-k=N_A(z),\qquad
 w(y):=y^{-k}C(y)=\det_{\mathbb C}\!\max(A,zI)^{1/2},
 \qquad w(0)=H_k .                                                  \tag{P1}
$$
Indeed $\Gamma D\Gamma=D^\dagger$ and $\Re D=D^\dagger D$.
For nonreal eigenvalues chirality exchanges the conjugate eigenspaces,
so each chirality sees exactly half of their common squared-height
space. For $s$ zero skew pairs, $M$ sees $s-k$ complex zeros by
the index. Units do not enter below one. This proves (P1) with
the original sign by F/anchors.md 4–52 and A/spectral_mass.md §§1–2.
In particular an extra quartet costs two complex counts here.
All square roots of real nonnegative determinants use the nonnegative
root.

Use $Q$ restricted to this chirality, mapping onto $n_*/81$ complex
coordinates. Its rows sum the 81 cell transports with coefficient
$1/9$, as in A/uv20_exact_blocking.md 27–64. Write
$$
 \delta=1/156,\qquad W_0=Q^\dagger,\quad P_0=W_0W_0^\dagger,\quad
 \mathcal H_0=\ker Q,\quad B=A+P_0 .
$$
Then $B\ge\delta I$ by (B1), whose direct proof uses
A/overlap334-gap-review.md 16–30. For any isometry $W$ onto the
orthogonal complement of a hard space $\mathcal H$ with compression
$F=A|_{\mathcal H}$ in form sense at least $\delta I$, split
$$
 A=\begin{pmatrix}A_{11}&C^\dagger\\ C&F\end{pmatrix},\qquad
 E=A_{11}-C^\dagger F^{-1}C,\quad
 S(\zeta)=A_{11}-\zeta I-C^\dagger(F-\zeta I)^{-1}C.
$$
Here the letter $C$ alone denotes a block of the matrix. For
$0<z<\delta$ we have exactly
$$
 \boxed{\begin{aligned}
 n(y)-k&=N_{S(z)}(0),\\
 w(y)&=\sqrt{\det F}\ \exp\!\left\{
   \tfrac12\int_0^{2\pi}\log|\det S(ze^{i\phi})|\,\frac{d\phi}{2\pi}
                    \right\}.
 \end{aligned}}                                                    \tag{P2}
$$
The first line follows by Hermitian block elimination of $A-zI$
including the zero eigenspace. For the second use
$\det(A-\zeta I)=\det(F-\zeta I)\det S(\zeta)$ and the angular
mean $\int\log|a-ze^{i\phi}|\,d\phi/(2\pi)=\log\max(a,z)$
for $a\ge0$, including equality by integrability of the logarithm.
All hard eigenvalues exceed $z$. The formula does not put an
absolute value inside any signed source expansion.

## 2. One fixed coarse matrix instead of a moving pencil

For $p=1,2,\ldots$ use
$$
 \mathcal H_p=A^p\mathcal H_0,\qquad
 P_p=\mathbf1_{\mathcal H_p^\perp},\quad
 W_{p+1}=\operatorname{polar}\big((A+P_p)^{-1} W_p\big).
$$
The recursion starts at $p=0$. Here polar takes a full-column
matrix $X$ to $X(X^\dagger X)^{-1/2}$. All these isometries have
the **same** coarse dimension, with $\operatorname{ran}W_p=\operatorname{ran}P_p$.
Let $F_p,C_p,E_p$ be the preceding blocks at $W_p,\mathcal H_p$.

The hard compressions obey $F_p\ge\delta I$ for every $p$.
Indeed the Rayleigh quotient of a positive matrix cannot decrease
when a vector is multiplied by that matrix, by nonnegative
covariance of $a^2$ and $a$ on the vector's spectral measure.
Start with $F_0\ge\delta I$. Thus $A$ is injective on $\mathcal H_p$,
and $A+P_p\ge(1+2/\delta)^{-1}I$ since
$\sqrt\delta\|(1-P_p)v\|\le\|A^{1/2}v\|+\|P_pv\|$.
Finally $(A+P_p)\mathcal H_p=\mathcal H_{p+1}$ proves the recursive
range assertion. In particular
$$
 \|(1-P_p)\mathbf1_{[0,z]}(A)\|\le (z/\delta)^p .                   \tag{P3}
$$
For a unit vector $A^p v\in\mathcal H_p$, $v\in\ker Q$,
successive applications of the hard gap give $\|v\|\le\delta^{-p}$.
Project that vector onto the low subspace and take adjoints.

In increasing order write $a_i$ for the eigenvalues of $A$,
$e_i$ for those of $E_p$. Then
$$
 a_i\le e_i,\qquad
 e_i\le a_i/(1-\eta_p(a_i))\quad(a_i<\delta),\qquad
 \eta_p(z)=(z/\delta)^{2p}.                                        \tag{P4}
$$
For the first inequality extend a coarse vector $u$ by the
minimizing hard component $-F_p^{-1}C_pu$. Its energy is the
$E_p$ energy and its norm is at least $\|u\|$. Apply min–max.
For the second project the first $i$ fine eigenvectors onto
$\mathcal H_p^\perp$. On their entire span this preserves at
least $1-\eta_p(a_i)$ of the squared norm by (P3). The minimized
energy cannot exceed the original energy. This also proves that
all such $i$ fit the coarse dimension. In particular
$$
 N_{E_p}(z)\le n(y)-k\le N_{E_p}(z/(1-\eta_p(z))).
$$

Every fine kernel vector lies in $\mathcal H_p^\perp$ for $p\ge1$.
Its orthogonal coarse coordinates are precisely $\ker E_p$, with
zero minimizing hard component. Thus excising these coordinates in
the determinant factorization gives
$\det' A=\det F_p\det' E_p$, where primes omit exact zeros.
Define
$$
 w_p(y)=\sqrt{\det F_p}\sqrt{\det\max(E_p,zI)},\qquad
 \varepsilon_p(y)=n_*\,\eta_p(y^2).
$$
For all $0<z\le\delta/2$,
$$
 \boxed{\quad w_p(0)=H_k,\qquad
 0\le \log\frac{w(y)}{w_p(y)}
  \le \eta_p(z)\,N_A(z)\le\varepsilon_p(y). \quad}                  \tag{P5}
$$
The zeros give identical factors. On positive slots the log
ratio is one half of the sum of
$\log_+(z/a_i)-\log_+(z/e_i)$, padding the coarse list by ones
if needed. Each summand for $a_i\le z$ lies between zero and
$-\log(1-\eta_p(z))\le2\eta_p(z)$. Thus the cost per low slot
tends to zero to prescribed order. A uniform total bound uses
only the explicit dimension.

The weight is still integrated in the original fine gauge
variables. In the physical scalar measure
$d\mu'_B=2^{-k'}p_L\,d\mu_B$ of (B2), $k'=6(N/3)^4$, the
factor in front of the coarse clipped determinant is exactly
$2^{k'}\sqrt{\det F_p}/p_L$. This factor is retained, with
no assertion of a uniform bound on it. $E_p$ is a spectral
calculation using the actual $Q$. It need not be the bare
coarse overlap or the squared physical Schur matrix $D'^\dagger D'$.

For fixed $p$ on a fixed choice of chirality, changing $m$ links
between admitted endpoints costs at most $C_p m$ in
$|\Delta\log\det F_p|+\|\Delta E_p\|_1$, where the norm is trace
norm in the common coarse coordinates. Indeed (B3)'s sign series
proof gives $\|\Delta A\|_1+\|\Delta Q\|_1\le Cm$.
In the recursion the inverse matrices have uniform bounds as
above, and the polar input has singular values at least $1/2$
since $\|A+P_p\|\le2$. The resolvent difference identity on fixed
contours for the inverse square roots gives a trace-norm bound
at each step. For the hard determinant and inverse use the ambient
matrix $(1-P_p)A(1-P_p)+P_p\ge\delta I$ with identity on the
coarse range. Its log determinant varies by at most $\delta^{-1}$
times its trace-norm change along the positive segment. Insert
the compressed inverse of this matrix in the Schur expression.
No locality constant uniform in growing $p$ is claimed.

## 3. A second-order expansion on the first lifted space

For $p=1$, $W=W_1=B^{-1}Q^\dagger(QB^{-2}Q^\dagger)^{-1/2}$.
Drop subscripts on the blocks, write
$Y=(1-P_1)B^{-1}W$ as a map to the hard space and set
$J=I+C^\dagger F^{-2}C$. Then
$$
 F^{-1}C=-YE,\qquad J=I+E Y^\dagger Y E,\qquad
 S(\zeta)=E-\zeta J-\zeta^2 E Y^\dagger(F-\zeta I)^{-1}Y E .
                                                                    \tag{P6}
$$
Indeed $A(W-F^{-1}C)=WE$ using the ambient hard embedding.
Apply $(1-P_1)B^{-1}$ on the left and use
$(1-P_1)B^{-1}Q^\dagger=0$. The last formula follows by
expanding the hard resolvent exactly. The matrix
$E_{\rm lin}=J^{-1/2}EJ^{-1/2}$ has an alternative hard factor
$\det F\det J$ under the square root. This gives the analogue
of (P5) with error $C n_* y^6$ for sufficiently small $y$.
In fact $(W-F^{-1}C)J^{-1/2}$ is an isometry onto
$\mathcal H_2^\perp$ since its image under $A$ lies in
$\mathcal H_1^\perp$. Its compression of $A$ is $E_{\rm lin}$.
For unit $x$ through height $a$ of $A$ and $v=(1-P_2)x$,
$$
 \langle P_2x,A P_2x\rangle
 \le a+(1+2a)(a/\delta)^4 .
$$
Use (P3) on both $x$ and $Ax$ in the cross term.
The denominator is at least $1-(a/\delta)^4$, so the ascending
compressed eigenvalues are between $a_i$ and $a_i+C a_i^4$
at small heights by min–max. $J$ is identity on $\ker E$,
so $\det' A=\det F\det J\det' E_{\rm lin}$. This proves the
stated error exactly as in (P5).

## 4. Conditional means, count tails and moments

Normalize $w(y)d\mu_B$ and $w_p(y)d\mu_B$ separately on $T$,
calling the probabilities $\pi_y,\widehat\pi_y$. Thus $\pi_y$ is
exactly the floor law conditional on $T$. Let
$Q_T(y)=\int_T w(y)d\mu_B$ and $\widehat Q_T$ use $w_p$.
Write $a=N_A(y^2)$ and $b=N_{E_p}(y^2)$ in this section only.
By (P5) the conditional likelihood ratio lies between
$e^{-\varepsilon_p(y)}$ and $e^{\varepsilon_p(y)}$. In particular,
for any integer $j$,
$$
 e^{-\varepsilon_p(y)}\widehat\pi_y\{b\ge j\}
 \le\pi_y\{a\ge j\}
 \le e^{\varepsilon_p(y)}
       \widehat\pi_y\{N_{E_p}(y^2/(1-\eta_p(y^2)))\ge j\}.            \tag{P7}
$$
The upper comparison keeps the law at $y$, shifting only the
count threshold. For $t^2\le\delta/2$ one also has
$$
 \boxed{\begin{aligned}
 0\le\log(Q_T(t)/\widehat Q_T(t))&\le\varepsilon_p(t),\\
 \int_0^t\left|\mathbb E_{\pi_y}a-\mathbb E_{\widehat\pi_y}b\right|
                \frac{dy}{y}
 &\le\left(1+\frac{C n_*}{4p}\right)\varepsilon_p(t),\\
 \int_0^t\left|\mathbb E_{\pi_y} f_y a^j-
                     \mathbb E_{\widehat\pi_y} f_y b^j\right|\frac{dy}{y}
 &\le C_j n_*^j\varepsilon_p(t),\quad j\ge1,\quad |f_y|\le1 .
 \end{aligned}}                                                     \tag{P8}
$$
Here $f_y$ is any jointly measurable field test, common to both
readings. Assume positive zero endpoints as in (O1).
The derivative of the first log ratio in $\log y$ is
$\mathbb E_{\pi_y}a-\mathbb E_{\widehat\pi_y}b$ almost everywhere
by the finite determinant formulas, also across ties by Fubini.
Its integral from zero is the endpoint log ratio since the two
zero endpoints agree. Bounded convergence follows from
$0\le w_p\le w\le1$. The change of probability on a bounded
test costs at most $C\varepsilon_p(y)$ times its supremum by
the likelihood bound and the trivial bound when $\varepsilon_p\ge1$.
Since $a-b\ge0$, the negative part of the derivative is thus at
most $C n_*\varepsilon_p(y)$. Integrate, using
$\int_0^t\varepsilon_p(y)\,dy/y=\varepsilon_p(t)/(4p)$.
The same reasoning bounds $\int_0^t\mathbb E_{\pi_y}(a-b)\,dy/y$
by the second right side. Use
$0\le a^j-b^j\le j n_*^{j-1}(a-b)$ and the change of probability
for the last line. This also controls integrated covariances of
the count with a common bounded test, since the change of the
test mean costs at most $C\varepsilon_p(y)$.

Define $\widehat D(t)$ by using the two coarse conditional means
of $b$ in (O1), with the same signs as there. Define
$\widehat L(t)=\log[t^2\widehat Q_{\mathcal A}(t)/
\widehat Q_{\mathcal I}(t)]$. Each of $|D(t)-\widehat D(t)|$ and
$|L(t)-\widehat L(t)|$ is at most $\varepsilon_p(t)$ by the first
line and exact endpoint matching. For the integral of the positive
part of the difference of conditional means, use twice the second
bound in (P8) by the Lipschitz property of positive part.

At fixed physical side and $t=\lambda^{r/2}$ of (O1), $Vt^4=o(1)$.
Already $p=1$ gives $o(1)$ for the signed diagnostics separately.
At $p=2$ the integrated absolute count cost is $O(V^2t^8)=o(1)$.
For fixed $t=O(1/N)$ and moment order $j$, any fixed $p>j+1$
gives $o(1)$ in the last line. Even at a larger threshold
$t^2<\delta/2$, choose $p$ so
$2p\log(\delta/t^2)\ge(j+2)\log n_*$. This gives an error at
most $C_j/n_*$ with no change of coarse dimension. For the pressure
scale $t=b_*$ in (O1) this takes $p=O(\log N/\log\beta)$.
These estimates transfer the diagnostics to explicit matrices.
They do not prove a bounded signed excess or a uniform bound on
the protected integral.
