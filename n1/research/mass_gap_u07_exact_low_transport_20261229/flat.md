# A quantitative test on the four-antiperiodic torus

[Overview](README.md) · [Exact reconstruction](recovery.md) · [Exact checks](check_flat.py)

This calculation is independent of the probability estimate in
[the moving argument](../overlap_adjoint_20261205/MovingObserver/README.md).
It uses the original flat stencil. A favorable flat or nearby history
does not establish typical behavior under the original sea.

## 1. Uniform bound with growing smoothing orders

Take compatible flat transports at **all** levels. The four commuting
holonomies can be diagonalized in the complex adjoint, with the
antiperiodic sign included on each direction. One way to see the
Fourier decomposition is to trivialize on the universal cover. In
each color character the allowed momenta satisfy the corresponding
four twisted boundary relations. A path on the cover differs from
its projection only by the prescribed boundary multipliers. The
coarse character has the same multipliers. Consequently a coarse
momentum $p\in[-\pi,\pi)^4$ has aliases
$q_r=(p+2\pi r)/M$ in the centered fine zone, for the odd spacing
ratio $M$. Choose the $M$ consecutive centered integer representatives
in each coordinate. A fixed spin and color component has one row
over those aliases, with amplitudes $\sigma H(q_r)$ in orthonormal
Fourier coordinates. The scalar includes the whole wave. Indeed the
row factor $M^2$ of the counting contraction cancels the $M^{-2}$
from the Fourier basis sizes. The remaining spin and color frame
isometries preserve all the norms below.

For $f$ odd define
$$
 w_f(t)=\frac{\sin(ft/2)}{f\sin(t/2)},\qquad
 h_f(q)=\prod_{\nu=1}^4 w_f(q_\nu)
$$
with removable values filled in. The [actual box identity (3)](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md)
gives
$$
 H(q)=h_M(q)^m\prod_{t=s+2}^N h_{M_{t-1,N}}(q)^{m_t-m_{t-1}},
 \qquad m=m_{s+1}\ge5,\quad m_t=J_t-1 .
$$
Here $m$ is a smoothing order only. Each extra exponent is zero or
one, and successive extra widths are at most $M/3,M/9,\ldots$.
The case of no steps has identity contraction and zero loss.

Write $k=\sum_\nu(1-\cos q_\nu)-1$ and
$\omega^2=k^2+\sum_\nu\sin^2 q_\nu$.
Expansion gives $\omega^2\ge1$. The squared height of the actual
free half-overlap is $e(q)=(1+k/\omega)/2$. If $e(q)<1/2$ then
$k<0$ and
$$
 e(q)\ge(1+k)/2=\sum_\nu\sin^2(q_\nu/2)\ge |q|^2/\pi^2.
$$
Take a height cutoff $0<H_0\le1/(2M)$ and $u=\pi M H_0\le\pi/2$.
Any low mode is principal, $r=0$ and $|p|\le u$. This also settles
a momentum exactly at zero when a twist cancels the spin sign.

For a shifted coordinate $r_\nu\ne0$ the base box satisfies
$$
 \frac{|w_M((p_\nu+2\pi r_\nu)/M)|}{|w_M(p_\nu/M)|}
 \le\frac{\pi |p_\nu|}{2(2\pi|r_\nu|-|p_\nu|)}
 \le\frac{u}{3|r_\nu|}.
$$
The first inequality uses the common numerator and the elementary
sine bounds, with the zero case by continuity. Every extra box has
ratio at most one. In fact $w_f$ is nonnegative and decreasing on
$[0,\pi/f]$ by its centered cosine sum. Beyond that interval up to
$\pi$ the numerator is at most one and the denominator at least
$f\sin(\pi/(2f))$, hence $|w_f|\le w_f(\pi/f)$.
The principal absolute argument is the smallest and lies in the
first interval.

Let $v=(u/3)^{2m}$. At a low principal mode the squared alias ratio is
$$
 \eta_p=\sum_{r\ne0}\frac{|H(q_r)|^2}{|H(q_0)|^2}
 \le (1+2\zeta(2m)v)^4-1 \le 10v < 1/64 .                           \tag{1}
$$
For the numerical step use $\zeta(2m)\le1+1/9$ by the integral
test and $v\le(11/21)^{10}<1/640$. The quotient of
$(1+20v/9)^4-1$ by $v$ increases and is below ten at $1/640$.

**The full Gram matters.** In a low bin the squared lost angle is
$\eta_p/(1+\eta_p)$ because the normalized row uses the sum over
all aliases. Thus the low angle is at most $1/8$ for every permitted
schedule and holonomy. Taking $H_0=1/(2M)$ in
[the kernel bound](SharpLowGap.lean) yields
$$
       Bx=0\quad\Longrightarrow\quad
       \|Dx\|^2\ge\frac{63}{256M^2}\|x\|^2 .
$$
At a fixed physical retained scale, division by $a^2$ leaves a fixed
physical floor. The stronger divergent conclusion needs a moving scale.

## 2. A reference bound stable under changes of rank

On a low principal bin $|H(q_0)|$ is bounded below by
$$
       b_m=(2/\pi)^{4m}(1-u^2/48)>0 .
$$
The base factors each cost at least $2/\pi$ before their powers.
For the extra factors the average of the cosines gives
$w_f(t)\ge1-f^2t^2/24$. Sum the losses over four coordinates and
use $\sum_{\rm extra} f^2/M^2\le1/8$. The product is at least one
minus the sum. Solving the principal coordinate from the row and
bounding the remaining aliases by (1) now gives, on summing bins,
$$
 \|E_{\rm ref}y\|\le\sqrt{10v}\,\|y\|+(\sigma b_m)^{-1}\|B_{\rm ref}y\|.
                                                                    \tag{2}
$$
Use the triangle inequality in the direct sum. No division by an
eigenvalue of the perturbed Gram is involved.

Apply [stability](SharpLowDrift.lean) with (2).
Suppose $\|(B_{\rm ref}-B)y\|\le r\|y\|$ on $\ker B$ and
$\|(D_{\rm ref}-D)x\|\le d\|x\|$ on the actual cut through height $h$.
The actual lost angle there is at most
$$
             \sqrt{10v} + r/(\sigma b_m) + (d+h)/H_0 .              \tag{3}
$$
Indeed a hidden vector has its reference low piece bounded by (2).
An actual low vector has reference high piece at most
$(d+h)\|x\|/H_0$. Pair those vectors and use duality.
This is useful whenever the right side is less than one.

For example divide each measurement by its own nonzero scalar.
If the path weights match and each transported matrix differs by at
most $\lambda$ in a coherent choice of frames, Jensen and the same
column sum give $r\le\lambda$ and $\sigma=1$ in (3). For microscopic
links let $\epsilon$ bound the adjoint link difference in those
frames. Then $\|H_W-H_{W,{\rm ref}}\|\le8\epsilon=:\Delta$, by the
four Laplacian and four first-difference terms. When $\Delta<1$
the Wilson gap remains at least $1-\Delta$. The sign difference
has norm at most $\Delta/(1-\Delta)$. To see this use the symmetric
resolvent formula for the sign, integrating $(H_W-it)^{-1}/\pi$
from $-T$ to $T$ and passing to the limit by diagonalization.
The difference is absolutely bounded by
$\Delta/(\pi((1-\Delta)^2+t^2))$. Thus $d\le\Delta/(2(1-\Delta))$
on the admitted links. These are deterministic sufficient conditions.
They impose compatibility on the entire measurement and make no
claim about the mass of a tube.

## 3. An exactly resolved finite example

Take side six, four antiperiodic axes, identity links, one step of
ratio three and order five. This example uses the wider squared cut
$1/2$ and is checked separately from (1). Allowed one-axis momenta
are odd multiples of $\pi/6$. Exactly the sixteen four-tuples of
$\pm\pi/6$ have $k<0$. With the twelve spin-color slots the low
dimension is 192, equal to the output dimension. Each low bin has
81 aliases. Up to the common normalization the three one-axis
amplitudes are $(1+\sqrt3)^5,(1-\sqrt3)^5,1$. Thus
$$
 1-\frac{(1+\sqrt3)^{40}}
          {((1+\sqrt3)^{10}+(1-\sqrt3)^{10}+1)^4}
 \ \in\ (1/10000,1/2500)
$$
is the squared lost angle, strictly positive. Normalizing after a
low cut would incorrectly give zero. The exact read has only its
principal component, equal to the measured Fourier sum divided
by the principal amplitude. Subtraction of the normalized projection
from a principal unit vector gives a hidden mixture attaining the
dual ratio. [check_flat.py](check_flat.py) verifies the full Gram
both in position and Fourier coordinates in $\mathbb Q(\sqrt3)$,
checks every bin and checks the signed multistep composition for
seven order and ratio schedules.
