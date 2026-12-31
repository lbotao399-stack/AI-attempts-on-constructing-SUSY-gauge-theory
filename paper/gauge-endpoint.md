# Why the gauge error is bounded over many steps

[November (122.4)–(122.7), pp. 991–994](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=991) · [The gluino term](mesh.md) · [The signs in the fit](tuning.md)

A bound of one unit per step allows an error of $m$ units over $m$
steps. In the stationary gauge calculation the error is a difference
of two endpoint values. All intermediate values cancel. Here is
the calculation with the slab cutoff of the original proof, including
the finite term produced by the slab.

## The coefficient at one endpoint

At resolution $v$, $P_v(d)$ measures the quadratic response of
[one half of the gauge log determinant minus the ghost log determinant](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/ExactRunning/Endpoints/Data.lean#L42-L54).
Use a unit color vector, polarization along axis 1 and opposite waves
along axis 0. Divide their mixed derivative by the number of sites
and take the quadratic coefficient in the external momentum.
The internal momentum $p$ lies in $(-\pi,\pi]^4$ with
[$|p_3|>d$](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/ExactRunning/Thermo/Unmask.lean#L40-L43),
$0<d\le1$. This cut leaves both internal lines on the same side of
the boundary because the component of the external momentum along axis 3 vanishes.

Write $r=|p|$ and $\omega=p/r$. The actual input is the pair of
[bounds on the integrand](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/ExactRunning/Endpoints/Total.lean#L61-L104).
The real integrand $f$ has $|f(p)|\le A/r^4$. Subtract the
[homogeneous term](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L125-L127)
on $0<r\le1$. With $C_A$ the adjoint Casimir in the source metric,

$$
 \left|f(p)-\frac{4C_A}{r^4}
  (\omega_1^2-4\omega_1^2\omega_0^2-1)\right|\le\frac{C}{r^3}.
$$

The constants $A,C$ must be independent of the endpoint. The
original proof obtains these two inequalities by first taking the
auxiliary mass to zero at fixed nonzero momentum.

For uniform $\omega$ on the unit three-sphere, symmetry gives
$\mathbb E\omega_1^2=1/4$. Rotating the first two axes by $\pi/4$
and cancelling odd powers gives
$\mathbb E\omega_1^4=3\mathbb E(\omega_1^2\omega_0^2)$.
Squaring the unit-length identity now gives

$$
 1=(4\cdot3+12)\mathbb E(\omega_1^2\omega_0^2),\qquad
 \frac{4C_A\,2\pi^2}{(2\pi)^4}
 \left(\frac14-\frac4{24}-1\right)
 =-\frac{11C_A}{24\pi^2}.
$$

With a radial cutoff this last number multiplies $\log(1/d)$.
The plane cut changes the finite term.

## The contribution of the slab

Set $t=|\omega_3|$. Its density on $[0,1]$ is
$4\sqrt{1-t^2}/\pi$, by slicing the sphere at polar angle
$\arccos t$. At fixed $t$ the other three coordinates are uniform
on the two-sphere of radius $\sqrt{1-t^2}$. The same rotation gives
$\mathbb E(\omega_1^2\omega_0^2\mid t)=(1-t^2)^2/(3\cdot5)$.
Thus the conditional mean of the angular factor is

$$
 \frac{1-t^2}{3}-\frac{4(1-t^2)^2}{15}-1
 =-\frac{14}{15}+\frac{t^2}{5}-\frac{4t^4}{15}.
$$

The allowed radii satisfy $d/t<r\le1$, so the integral of the
homogeneous term with measure $d^4p/(2\pi)^4$ is

$$
 \frac{C_A}{2\pi^2}\frac4\pi
 \int_d^1\sqrt{1-t^2}
 \left(-\frac{14}{15}+\frac{t^2}{5}-\frac{4t^4}{15}\right)
 \log(t/d)\,dt .
$$

To evaluate the integral extended to zero, integrate the derivative
of $t^{a+1}(1-t^2)^{3/2}$ for $a>-1$. It gives

$$
 \mathbb E t^{a+2}=\frac{a+1}{a+4}\mathbb E t^a .
$$

For the initial logarithmic moment put $t=\sin u$.
The integrals of $\log\sin u$ and $\log\cos u$ from $0$ to $\pi/2$
are equal. Adding them and using $\sin(2u)=2\sin u\cos u$ gives
$-\pi\log2/2$ for each. Integration by parts gives

$$
 \int_0^{\pi/2}\cos(2u)\log\sin u\,du
 =-\int_0^{\pi/2}\cos^2u\,du=-\pi/4 .
$$

Now differentiate the recurrence. The derivative under the integral
is dominated locally in $a$ by $t^{(a-1)/2}|\log t|$, integrable at
zero. In order,

$$
\begin{aligned}
 \mathbb E\log t
 &=\frac4\pi\int_0^{\pi/2}\cos^2u\log\sin u\,du=-\log2-\frac12,\\
 \mathbb E(t^2\log t)&=\frac1{16}-\frac14\log2,\\
 \mathbb E(t^4\log t)&=\frac5{96}-\frac18\log2 .
\end{aligned}
$$

The normalized angular integral from $0$ to $1$ therefore equals

$$
 -\frac{11}{12}\log(1/d)+\frac{11}{12}\log2+\frac{67}{144}.
$$

Subtract the integral over $0<t<d$. Its sign is positive, since
both the angular factor and $\log(t/d)$ are negative there. More
precisely, for $0\le t\le1$,

$$
 \left|\sqrt{1-t^2}\left(\frac{14}{15}-\frac{t^2}{5}
 +\frac{4t^4}{15}\right)-\frac{14}{15}\right|
 \le t^2+\frac{t^2}{5}.
$$

Indeed the polynomial in parentheses lies in $[0,1]$,
$1-\sqrt{1-t^2}\le t^2$ and $|-1/5+4t^2/15|\le1/5$.
Since $\int_0^d t^a\log(d/t)\,dt=d^{a+1}/(a+1)^2$, the quantity
to subtract **before** multiplication by $C_A/(2\pi^2)$ satisfies

$$
 \left|\frac4\pi\int_0^d\sqrt{1-t^2}
  \left(\frac{14}{15}-\frac{t^2}{5}+\frac{4t^4}{15}\right)
  \log(d/t)\,dt -\frac{56d}{15\pi}\right|
 \le\frac{8d^3}{15\pi}.
$$

## The endpoint has a limit

Use (122.6),
$H_v(d)=P_v(d)+11C_A\log(1/d)/(24\pi^2)$.
The remainder inside the unit ball is integrable by the bound $C/r^3$.
Outside, $|f|\le A$. Hence $H_v(0)$, the limit as $d$ decreases to
zero, is the sum of the integral of the remainder inside the ball, the
integral of $f$ outside it and the finite slab term

$$
 \frac{C_A}{2\pi^2}\left(\frac{11}{12}\log2+\frac{67}{144}\right).
$$

In particular, the limit is uniform in $v$. For $r\ge d$ the omitted
angular fraction is at most $4d/(\pi r)$. For $r<d$ bound it by one.
The omitted volume outside the ball is at most $2d(2\pi)^3$. Thus

$$
\begin{aligned}
 |H_v(d)-H_v(0)|
 &\le \frac{2C_A d}{\pi^3}
 +\frac{C}{8\pi^2}\left(d+\frac{4d}{\pi}\log(1/d)\right)
 +\frac{A d}{\pi}.
\end{aligned}
$$

Here the first term uses the simpler angular bound
$4\int_0^d\log(d/t)\,dt/\pi=4d/\pi$. The finite slab term is
common to the different resolutions. The rest of $H_v(0)$ can depend
on the stationary action at $v$.

## How the coarse cut pulls back

For a block ratio $L$ the [coarse cut at $Ld$](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/ExactRunning/Thermo/Unmask.lean#L21-L38)
keeps $\operatorname{dist}(Lp_3,2\pi\mathbb Z)>Ld$ on the fine grid.
At $d\le\pi/L$ it removes $L$ disjoint intervals of half-width $d$
on the momentum circle, up to their endpoints. One is the interval
already removed in $P_{v+1}(d)$. The $L-1$ other intervals have
$|p_3|\ge2\pi/L-d\ge\pi/L$. The outer estimate $|f(p)|\le A/r^4$
applies also inside the unit ball. With $P_{v+1}^{\rm pull}$ the
response for the pulled-back cut, this gives

$$
 \left|P_{v+1}(d)-P_{v+1}^{\rm pull}(Ld)\right|
 \le\frac{2d(L-1)(2\pi)^3}{(2\pi)^4}\,A\left(\frac L\pi\right)^4
 =\frac{A L^4(L-1)d}{\pi^5}.
$$

This checks the [change of cut](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/ExactRunning/Endpoints/Total.lean#L57-L66)
at fixed $L$. The determinant identity at matched cuts is a separate
input.

## Cancellation on a window

One step from $v+1$ to $v$ contributes
$u_{g,v}$. The [one-step identity](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/ExactRunning/Dyne/Telescope.lean#L35-L51)
uses $d$ on the fine lattice and $Ld$ on the coarse lattice. Its
input includes the classical matching, the local chart and the
comparison of the two projected fluctuation determinants. The
[stationary construction](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/ExactRunning/Final/OakRecord.lean#L35-L60)
supplies this comparison for its own action. With
$\ell=11 C_A\log L/(24\pi^2)$ the change of logarithms gives

$$
 u_{g,v}+\ell
 =\lim_{d\downarrow0}\bigl(H_{v+1}(d)-H_v(Ld)\bigr)
 =H_{v+1}(0)-H_v(0).
$$

For $m$ steps towards shorter distances, beginning at resolution
$s$, the minus sign in (122.4) reverses the direction. At depth $N$
the [index of the charge](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/ExactRunning/Final/Gold.lean#L27-L42)
is $N-1-v$. With $C_g$ the common bound on the endpoints,

$$
 G=-\sum_{\substack{v=s,\ldots,s+m-1\\\text{block steps}}}u_{g,v},
 \qquad G-m\ell=H_s(0)-H_{s+m}(0),\qquad |G-m\ell|\le2C_g .
$$

For the last inequality one can also [telescope before passing to
the limit](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/ExactRunning/Dyne/Telescope.lean#L61-L94).
Take $m$ fixed, use $d,Ld,\ldots,L^m d$ and then send $d$ to zero.
This proves the bound with no need to know the finite constant or
the limit of each separate endpoint. The angular evaluation and
uniform modulus above are additional written calculations. The
[exact test](check_screening.py) checks the polynomial and logarithmic
moments.
