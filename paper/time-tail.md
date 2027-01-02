# Removing a fixed number of time slices

[Equal-time bound](time-separation.md) · [Valence limit](valence.md) · [Massless pair](susceptibility.md) · [Exact matrix tests](check_time_separation.py)

Use the sharp or smooth massless law under the
[small-mode hypotheses](low-modes.md#the-sharp-and-smooth-laws).
Take $N\to\infty$ and the sharp radius $t\to0$ or the smooth
coupling $g\to0$, respectively. Write $|x_3-y_3|_N$ for the least
absolute time difference modulo $N$ and $K(z)$ for the
[free spin propagator](valence.md#a-matrix-element-at-fixed-lattice-displacement).
For every fixed integer $r\ge0$,

$$
\boxed{
\liminf\frac1{N^4}
 \sum_{\substack{x,y\ \text{matter sites}\\ |x_3-y_3|_N>r}}
 \langle B_+(x)B_-(y)\rangle
 \ \ge\
 3\sum_{\substack{z\in\mathbb Z^4\ \text{displacements}\\|z_3|>r}}
 \|K(z)\|_{\rm HS}^2 .}
$$

The right side is positive. Multiplying it by $r^2$ and sending
$r\to\infty$ gives $3/\pi^2$. The order matters. The estimate
does not allow $r$ to grow as the inverse lattice spacing.
A [quantitative estimate](moving-times.md) allows $r\to\infty$
with $r^2 b\log(e/b)\to0$, where $b$ is the error in the
[singular-value count](valence.md).

## Why an inverse with a small mass needs a correction

Use the [matrices of the commutator bound](time-separation.md#from-the-inverse-to-the-overlap-matrix)
at an invertible field,

$$
 S=D^{-1}-1,\qquad B=(1+mS)^{-1},\qquad A=SB,\qquad B=1-mA .
$$

The commutator compares sums with weights $|h(x)-h(y)|^2$.
If every neighbor has weight zero then $h$ is constant. Such
weights cannot remove times $0,\pm1$ while retaining larger
separations. Entrywise comparison also fails. On a chain take the
real skew matrix with superdiagonal one, subdiagonal minus one
and all other entries zero. For six sites,

$$
 S_{03}=0,\qquad
 (S(1+mS)^{-1})_{03}
 =\frac{m^2(1+m^2)}{1+5m^2+6m^4+m^6}.
$$

The leading principal minors of $1+mS$ start at $1,1$ and each
next one is the preceding one plus $m^2$ times the one before that.
The displayed entry follows by deleting row 3 and column 0 in the
cofactor formula for $B$ and using $A=(1-B)/m$. This tests the matrix
argument alone.

## Change the subspace before estimating the inverse

Let $R_u$ be the orthogonal projection on the output slice of time
$u$. For $N>2r+1$ let $P_u$ project on the $2r+1$ input slices at
distance at most $r$ from $u$. With $P=P_u$, let $J$ project onto
the range of $B^\dagger P$. In particular $PB(1-J)=0$ and
$\operatorname{Tr}J=\operatorname{Tr}P$, since $B$ is invertible.

$$
\begin{aligned}
 R_u A(1-J)&=R_u S(1-P)B(1-J),\\
 P(1-J)&=mP A(1-J),\\
 R_u A(1-P)&=R_u A(1-J)+R_u A(J-P).
\end{aligned}
$$

The first term on the last line has Hilbert–Schmidt norm at most
$\|R_u S(1-P)\|_{\rm HS}$. To estimate the second, use the
Schatten norm $\|X\|_4^4=\operatorname{Tr}\big[(X^\dagger X)^2\big]$.
Squaring $P-J$ gives the two diagonal blocks $P(1-J)P$ and
$(1-P)J(1-P)$. The traces of their squares agree since

$$
\begin{aligned}
 \operatorname{Tr}\big[(P-PJP)^2\big]
   &=\operatorname{Tr}P-2\operatorname{Tr}PJ+\operatorname{Tr}PJPJ,\\
 \operatorname{Tr}\big[((1-P)J(1-P))^2\big]
   &=\operatorname{Tr}J-2\operatorname{Tr}PJ+\operatorname{Tr}PJPJ .
\end{aligned}
$$

It follows that

$$
 \|P-J\|_4^4=2\|P(1-J)\|_4^4\le 2m^4\|P A\|_4^4 .
$$

Indeed multiplying by $1-J$ on the right compresses
$A^\dagger P A$ on both sides in the Hilbert–Schmidt norm.
For the product, take the trace pairing of $X^\dagger X$ with
$Y Y^\dagger$. Cauchy–Schwarz gives
$\|XY\|_{\rm HS}^2\le\|X\|_4^2\|Y\|_4^2$.
For any orthogonal projection $P$,

$$
 \|P A\|_4^4=\|P A A^\dagger P\|_{\rm HS}^2
 \le \operatorname{Tr}P(AA^\dagger)^2 .
$$

The sum over $u$ counts each output slice once and each discarded
input slice $2r+1$ times. Applying Cauchy–Schwarz to that sum gives

$$
\begin{aligned}
 \sum_{u\ {\rm times}}\|R_u A(J_u-P_u)\|_{\rm HS}^2
 &\le
 \left(\sum_{u\ {\rm times}}\|R_u A\|_4^4\right)^{1/2}
 \left(2m^4\sum_{u\ {\rm times}}\|P_u A\|_4^4\right)^{1/2}\\
 &\le \sqrt{2(2r+1)}\,m^2\operatorname{Tr}\big[(A^\dagger A)^2\big] .
\end{aligned}
$$

This uses no bound on the least singular value of $D$.

## Removing the mass in the measurement

Let $d=12N^4$. A squared singular value $q$ of $S$ gives
$q/(1+m^2q)$ for $A$ and $v=(1+q)/(1+m^2q)$ for $D_m^{-1}$.
The [count for $v$](valence.md#the-inverse-with-a-mass) gives the
expected fraction above $s$ at most
$\min(1,32400/s^2+144b^2)$ and $v\le m^{-2}$.
Here $b$ is the error of the corresponding gauge law in that count.
Integrate $2s$ times the fraction, splitting at $s=1$.

$$
 \frac{m^2}{d}\mathbb E\operatorname{Tr}\big[(A^\dagger A)^2\big]
 \le m^2\bigl(1+64800\log(m^{-2})\bigr)+144b^2/m^2 .
$$

Choose $m=\sqrt b$ eventually. The right side tends to zero.
On taking the square root of the sum of squares over $u$, matrix
entries and the massless gauge probability, the triangle inequality
now gives

$$
\begin{aligned}
 &\left(\frac1{N^4}\mathbb E\sum_{u\ {\rm times}}
    \|R_u A(1-P_u)\|_{\rm HS}^2\right)^{1/2}\\
 &\quad\le
 \left(\frac1{N^4}\mathbb E\sum_{u\ {\rm times}}
    \|R_u S(1-P_u)\|_{\rm HS}^2\right)^{1/2}
 +\left(\frac{\sqrt{2(2r+1)}\,m^2}{N^4}
     \mathbb E\operatorname{Tr}\big[(A^\dagger A)^2\big]\right)^{1/2}.
\end{aligned}
$$

Use $A=(D_m^{-1}-1)/(1-m)$ on the left. The identity has no
retained entry. By the [summed mean-square convergence](valence.md#all-displacements-at-once),
the square of the left side tends to the sum in the box. The factor
three is the color trace. Unitary transports leave the squared norms
unchanged. On the right use the [symmetric pair bound](time-separation.md#from-the-inverse-to-the-overlap-matrix),
including the nonnegative singular contribution. This proves the
box without an upper bound on the massless susceptibility.

## Size of the free tail

Use $p$ for the four-dimensional lattice momentum and $B(p),R(p)$
for the [free Wilson functions](valence.md#the-common-trace-limit).
For $z\ne0$ the spin matrix is the Fourier coefficient at $z$ of

$$
 -\mathrm i\frac{\gamma\cdot\sin p}{R(p)+B(p)}
$$

with the Euclidean contraction and phase $e^{-\mathrm i p\cdot z}$.
Subtract the $2\pi$-periodization of
$-2\mathrm i\,\gamma\cdot p\,e^{-|p|^2}/|p|^2$. Near zero use
$(R+B)(R-B)=|\sin p|^2$ and $R-B=2$ at zero.
On putting $p=\rho u$, $1/2\le|u|\le2$, the numerator
$(R-B)\sin(\rho u)/\rho$ and denominator
$|\sin(\rho u)|^2/\rho^2$ extend smoothly as even functions of
$\rho$ with values $2u$ and $|u|^2$. Subtracting the central
Gaussian term cancels the constant after multiplication by $\rho$.
Taylor's formula on the annulus bounds each derivative of order $j$
of this difference by $C_j |p|^{1-j}$ for $0\le j\le4$.
The other periodized terms are smooth. At the other zeros of
$\sin p$ use $R+B>0$ directly.

All fourth derivatives of the remainder are integrable. Boundary
terms on a sphere of radius $\rho$ use at most three derivatives
and tend to zero since its area is $2\pi^2\rho^3$. Integrate by
parts four times on an axis with $|z_i|\ge |z|/2$. The error in
the Fourier coefficient is bounded by $C/|z|^4$ in Hilbert–Schmidt norm.
For the subtracted part use
$e^{-|p|^2}/|p|^2=\int_1^\infty e^{-s|p|^2}\,ds$. Its scalar transform is

$$
 \int_1^\infty \frac{e^{-|z|^2/(4s)}}{(4\pi s)^2}\,ds
 =\frac{1-e^{-|z|^2/4}}{4\pi^2|z|^2}.
$$

Apply $2\gamma\cdot\partial_z$. The omitted exponential and its
derivative obey the same error bound for $|z|\ge1$. Thus

$$
 \left\|K(z)+\frac{\gamma\cdot z}{\pi^2|z|^4}\right\|_{\rm HS}
 \le\frac{C'}{|z|^4},\qquad
 \left|3\|K(z)\|_{\rm HS}^2-\frac{12}{\pi^4|z|^6}\right|
 \le\frac{C''}{|z|^7}.
$$

For $n$ a positive integer, sum over the spatial displacement $y$.
Scaling by $n$ gives a Riemann sum of mesh $1/n$. On each annulus
$2^j\le |y|/n<2^{j+1}$ with $j\ge0$, at most
$(2^{j+2}n+1)^3$ points contribute. The sixth power in the
denominator makes these bounds summable uniformly in $n$.
The seventh-power error has an additional factor $1/n$.

$$
\begin{aligned}
 \lim_{n\to\infty}n^3
   \sum_{y\in\mathbb Z^3\ {\rm displacements}}3\|K(y,\pm n)\|_{\rm HS}^2
 &=\frac{12}{\pi^4}\int_{\mathbb R^3}\frac{d^3u}{(1+|u|^2)^3}\\
 &=\frac{48}{\pi^3}\int_0^{\pi/2}\sin^2 v\cos^2 v\,dv
 =\frac3{\pi^2}.
\end{aligned}
$$

The substitution is $|u|=\tan v$. The sum of $n^{-3}$ for $n>r$
lies between $1/(2(r+1)^2)$ and $1/(2r^2)$. Both signs of the
time displacement occur. This proves the coefficient $3/\pi^2$
of the tail, and its strict positivity at every fixed $r$.

## The response at small frequency

For $\theta_N=2\pi j_N/N$ converging to $\theta$ use the
[commutator](time-separation.md#from-the-inverse-to-the-overlap-matrix)
with $h(x)=e^{\mathrm i\theta_N x_3}$. The weights are bounded by
two after dividing by two. The same valence limit gives

$$
\begin{aligned}
 &\liminf\frac1{N^4}
 \sum_{\substack{x,y\\\text{matter sites}}}
 (1-\cos(\theta_N(x_3-y_3)))\langle B_+(x)B_-(y)\rangle\\
 &\qquad\ge
 3\sum_{z\in\mathbb Z^4\ {\rm displacements}}
 (1-\cos(\theta z_3))\|K(z)\|_{\rm HS}^2 .
\end{aligned}
$$

Divide the right side by $\theta^2\log(1/|\theta|)$ and send
$\theta$ to zero. The result is $3/\pi^2$. Indeed for
$n\le1/|\theta|$ the difference from $\theta^2 n^2/2$ in the
weight is at most $\theta^4 n^4/24$. The sum of these errors
against $n^{-3}$ and the sum on the complementary range are each
bounded by a constant times $\theta^2$. The term in $n^{-1}$
gives the logarithm. For any positive tolerance, the two slice
coefficients multiplied by $n^3$ are within that tolerance of
$3/\pi^2$ from a fixed $n$ onwards. The finitely many earlier
terms vanish after division.

There is also a joint conclusion. Take any nonzero $\theta_N\to0$
on the allowed grids and divide the **left** finite sum by
$\theta_N^2$. On the valence side keep only a fixed finite set of
displacements. Its weights tend to $z_3^2/2$. Increasing this set
gives an infinite sum by the slice limit just proved. Hence the
divided massless response tends to $+\infty$. This argument alone gives
no rate. [The joint estimate](moving-times.md#send-momentum-and-cutoff-to-zero-together)
gives a logarithm up to the smaller of $1/|\theta_N|$ and $1/\sqrt b$.
