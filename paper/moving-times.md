# Time separations that grow with the lattice

[The two gauge laws](valence.md) · [Removing fixed slices](time-tail.md) · [Exact checks](check_moving_times.py)

Take the massless smooth or sharp gauge law of the
[small-mode estimate](low-modes.md#the-sharp-and-smooth-laws).
Use $b$ from the [singular-value count](valence.md), including the
term $N^{-2}$ for the matter period $N$. Take $N\to\infty$ and $b\to0$.
For the [two subtracted gluino bilinears](sources.md#which-bilinear-is-odd)
the fixed-slice bound extends to integers $r\to\infty$ satisfying
$r^2 b\log(e/b)\to0$. With $|x_3-y_3|_N$ the least time distance
on the torus,

$$
\boxed{
\liminf\frac{r^2}{N^4}
 \sum_{\substack{x,y\ \text{matter sites}\\ |x_3-y_3|_N>r}}
 \langle B_+(x)B_-(y)\rangle
 \ \ge\ \frac3{\pi^2}.}
$$

For any nonzero lattice frequencies $\theta_N=2\pi j_N/N\to0$ put
$R=\min(1/|\theta_N|,1/\sqrt b)$. There is also a joint logarithmic
bound

$$
\boxed{
 \liminf\frac{1}{N^4\theta_N^2\log R}
 \sum_{\substack{x,y\\\text{matter sites}}}
 (1-\cos(\theta_N(x_3-y_3)))\langle B_+(x)B_-(y)\rangle
 \ \ge\ \frac3{\pi^2}.}
$$

The logarithm stops at the smaller scale. In particular the result
does not assert a logarithm of the full period at the lowest frequency.
Both estimates use the original **massless** vacuum, including the
nonnegative numerator at singular fields. A mass below occurs only
in a matrix used to estimate the response.

## A rate for the measured propagator

Write $D_m=m+(1-m)D$ for the massive overlap and use the
[ordered transports and free Fourier coefficients](valence.md#a-matrix-element-at-fixed-lattice-displacement)
$T(x,x+z)$ and $K(z)$, taking the steps of the path in increasing
axis order. Take $-N/2\le z_i<N/2$ as representatives and set
the transported block to zero elsewhere. For $N\ge16$ and
$0<m\le1/2$ we prove

$$
\begin{aligned}
 &\left(\frac1{12N^4}\mathbb E
 \sum_{\substack{x\ \text{matter sites}\\z\in\mathbb Z^4\ \text{displacements}}}
 \|D_m^{-1}(x,x+z)T(x,x+z)^\dagger-K(z)\otimes1_3\|_{\rm HS}^2
 \right)^{1/2}\\
 &\qquad\le 2^{22}(m+b/m)\sqrt{1+\log(1/m)} .
\end{aligned}
$$

Here $\mathbb E$ uses the gauge probability specified above and
$\|X\|_{\rm HS}^2=\operatorname{Tr}X^\dagger X$.
The rate uses one commutation per crossed step. Expanding a long
power into all its paths would lose this estimate.

### Transport one shift

For a spin matrix $f(p)$ on the momentum torus let $f_z$ be its
Fourier coefficient with phase $e^{-\mathrm i p\cdot z}$ and measure
$d^4p/(2\pi)^4$. The dot and $|z|$ use the Euclidean metric.
Use the first derivative norm

$$
 \|f\|_{H^1}^2 =
 \int\left(\|f(p)\|_{\rm HS}^2+
  \sum_{i\ {\rm axes}}\|\partial_i f(p)\|_{\rm HS}^2\right)
 \frac{d^4p}{(2\pi)^4}
 =\sum_{z\in\mathbb Z^4\ {\rm displacements}}(1+|z|^2)\|f_z\|_{\rm HS}^2 .
$$

Here $\partial_i$ differentiates in $p_i$. The equality follows by
Fourier orthogonality. Lift $f$ to the gauge field by the blocks

$$
 \widehat f(x,x+z)=\chi(z)(f_z\otimes1_3)T(x,x+z),\qquad
 \chi(z)=\min(1,\max(0,2-8|z|_\infty/N)),
$$

where $|z|_\infty$ is the largest absolute coordinate.
For a matrix on the finite lattice take the norm
$\|X\|_2^2=\mathbb E\|X\|_{\rm HS}^2/(12N^4)$.
In particular $\widehat{1}=1$ and
$\|\widehat f\|_2^2=\tfrac14\sum_{z\ {\rm displacements}}\chi(z)^2\|f_z\|_{\rm HS}^2$.
The factor is $3/12$.

Take a signed unit step $v$ with shift $T_v$, including the
antiperiodic sign. The two contributions to the block of displacement
$z+v$ in $T_v\widehat f-\widehat{e^{\mathrm i p\cdot v} f}$ have
the same spin coefficient $f_z$. There is no wrap of the
displacement labels because of $\chi$. The base site may wrap.

* If $\chi(z)\ne\chi(z+v)$, then $|z|\ge N/8-1\ge N/16$.
  Hence $|\chi(z)-\chi(z+v)|\le8/N\le128|z|/N^2$.
* Move $v$ past at most $2|z|$ matter steps and cancel any inverse
  pair. The seam signs agree. Each swap costs four fine plaquettes
  and a factor two for the [adjoint action](regulator.md#2-which-plaquettes-enter-the-sign-function).
  For any translated fine plaquette the root mean square of
  $\|1-U_p\|$ over $x$ and the gauge law is at most $b/240$.
  On the sharp support use $t\le b/480$. For the smooth weight
  the sum over translated sites for each specified plaquette is
  bounded by the sum over **all** fine plaquettes in the
  [mean square estimate](low-modes.md#the-sharp-and-smooth-laws).
  Thus the two transports differ in root mean square operator norm
  by at most $16|z|b/240$.

Use the triangle inequality and the color factor $1/2$ in the norm.
The Wilson kernel $H_W$ has eight such shifts with spin coefficients
of norm one. Its constant term commutes with this lift in the sense
of left multiplication. Writing $H_0(p)$ for the free kernel gives

$$
\begin{aligned}
 \|T_v\widehat f-\widehat{e^{\mathrm i p\cdot v} f}\|_2
 &\le65b\|f\|_{H^1},\\
 \|H_W\widehat f-\widehat{H_0 f}\|_2 &\le520b\|f\|_{H^1}.
\end{aligned}
$$

### Pass to the sign without expanding paths

For real $w$ put $h=(H_0-\mathrm i w)^{-1}f$. Then

$$
 (H_W-\mathrm i w)^{-1}\widehat f-\widehat h
 =-(H_W-\mathrm i w)^{-1}
 \big(H_W\widehat h-\widehat{H_0 h}\big).
$$

The free gap is one and $\|\partial_i H_0\|\le2$ by differentiating
the two shifts on axis $i$. The inverse derivative inserts
$-\partial_i H_0$ between two inverses. Taking the norm over four
derivative slots gives

$$
 \|h\|_{H^1}\le
 \left(\frac1{\sqrt{1+w^2}}+\frac4{1+w^2}\right)\|f\|_{H^1},
 \qquad
 \|(H_W-\mathrm i w)^{-1}\|\le\frac2{\sqrt{1+w^2}} .
$$

The second estimate uses the [Wilson gap](ported-terms.md#the-wilson-gap-carries-over).
Integrate the resolvent identity over a symmetric interval with
measure $dw/\pi$ and let its length tend to infinity. At a nonzero
real eigenvalue $\lambda$ the odd imaginary part integrates to zero
and the real part integrates to $\operatorname{sign}\lambda$.
The norm of the difference has an integrable bound
$5200 b\|f\|_{H^1}/(1+w^2)$. Multiplication by $\gamma_5/2$
and $1-m$ gives, for the free symbol $D_m(p)$,

$$
 \|D_m\widehat f-\widehat{D_m(p)f}\|_2\le2600 b\|f\|_{H^1}.
$$

### Bound the free inverse and restore the omitted displacements

Take $f(p)=D_m(p)^{-1}$. The massless free inverse $D(p)^{-1}$ need
only be evaluated away from zero momentum in the integrals. For $p\in[-\pi,\pi]^4$, let $u(p)$ be the common squared
singular value of the free massless overlap. The
[free-symbol bound](large-fields.md#free-pfaffian-without-a-volume-dependent-minimum-eigenvalue)
before choosing a single axis gives

$$
 u(p)\ge\frac1{14}\sum_{i\ {\rm axes}}(1-\cos p_i)
 \ge\frac{|p|^2}{7\pi^2},\qquad
 m^2+(1-m^2)u(p)\ge\frac{m^2+|p|^2}{100}.
$$

The cosine estimate uses $\sin v\ge 2v/\pi$ on $[0,\pi/2]$.
In the free symbol $H_0^2$ is scalar. Dividing $H_0$ by its norm
to obtain the sign costs at most twice the derivative bound, since
its norm is at least one. Thus $\|\partial_iD_m(p)\|\le2$.
Write $\rho=|p|$. In spin dimension four this yields

$$
\begin{aligned}
 \|f(p)\|_{\rm HS}
 &\le\frac{20}{\sqrt{m^2+\rho^2}}\le\frac{140}{m^2+\rho^2},\\
 \|\partial_i f(p)\|_{\rm HS}&\le\frac{400}{m^2+\rho^2},\\
 \|f(p)-D(p)^{-1}\|_{\rm HS}
 &=m\|f(p)(1-D(p))D(p)^{-1}\|_{\rm HS}
 \le\frac{200m}{\rho\sqrt{m^2+\rho^2}} .
\end{aligned}
$$

The cube lies in the ball of radius $2\pi$. For both squared
denominators use the larger integral

$$
 \frac1{8\pi^2}\int_0^{2\pi}\frac{\rho\,d\rho}{m^2+\rho^2}
 \le\frac{1/2+\log(2\pi/m)}{8\pi^2}\le 1+\log(1/m).
$$

It follows that $\|f\|_{H^1}\le1024\sqrt{1+\log(1/m)}$.
Since $\widehat{D_m(p)f}=1$ and $\|D_m^{-1}\|\le1/m$, the
difference between $D_m^{-1}$ and $\widehat f$ costs at most
$2600(b/m)\|f\|_{H^1}$. Undoing the transport is isometric.
Restoring all coefficients omitted by $\chi$ costs at most
$4\|f\|_{H^1}/N$, since $1-\chi(z)\le8|z|/N$ on the entire
integer lattice. Finally replacing $f$ by $D(p)^{-1}$ costs at most
$100m\sqrt{1+\log(1/m)}$. Use $2/N\le m+b/m$ to obtain the
claimed rate.

## Group the output times before removing a growing interval

Choose $m=\sqrt b$ and use
$S=D^{-1}-1$, $B=(1+mS)^{-1}$ and
$A=SB=(D_m^{-1}-1)/(1-m)$ as in the
[projection proof](time-tail.md#change-the-subspace-before-estimating-the-inverse).
In the same root mean square with denominator $N^4$, the error of
the transported $A$ from its free massless value is at most a
constant times $\sqrt{b\log(e/b)}$. Indeed $1/(1-m)\le2$ eventually
and the free inverse is square integrable by the preceding estimates.
Off the diagonal the free value is $K(z)\otimes1_3$.

In the proof for one output slice the correction involved the
fourth root of $2r+1$. Grouping the outputs removes this loss.
Fix $0<\epsilon<1$ and let $l=\lfloor\epsilon r\rfloor$, eventually
positive. Partition the time circle into consecutive intervals
of length $l$, with one possible shorter interval. For each
interval $I$ let $R_I$ project on its output times and $P_I$ on
the input times within $r$ of $I$. The projections $R_I$ sum to
one. Each input time is counted in at most
$4+\lceil(2r+1)/l\rceil$ of the $P_I$, since apart from the two
ends and the possible short interval, each intersected interval
uses $l$ times from an arc of length $2r+1$.

Take $J_I$ to project onto the range of $B^\dagger P_I$.
The [two projection identities](time-tail.md#change-the-subspace-before-estimating-the-inverse)
depend only on the projections, so

$$
\begin{aligned}
 R_I A(1-J_I)&=R_I S(1-P_I)B(1-J_I),\\
 \sum_{I\ {\rm intervals}}\|R_I A(J_I-P_I)\|_{\rm HS}^2
 &\le\sqrt{2(4+\lceil(2r+1)/l\rceil)}\,
 m^2\operatorname{Tr}[(A^\dagger A)^2].
\end{aligned}
$$

Indeed the trace bounds in the two Cauchy–Schwarz factors count
the output once and the inputs with the multiplicity just bounded.
After expectation and division by $N^4$, the
[fourth-moment estimate](time-tail.md#removing-the-mass-in-the-measurement)
bounds the last line by a constant depending only on $\epsilon$
times $b\log(e/b)$.

Every retained block in $R_I S(1-P_I)$ has time distance greater
than $r$. Every block of $A$ at time distance greater than $r+l$
is retained in $R_I A(1-P_I)$. The first displayed identity,
$\|B\|\le1$ and the triangle inequality therefore bound the root
mean square of $S$ beyond $r$ from below by that of the free
kernel beyond $r+l$, less the two errors. In passing to the free
kernel, the comparison is with the **zero extension** of the
transported blocks. Thus it includes the free tail outside the
box. Both errors vanish after multiplication by $r$. Since
$r/N\to0$, eventually $r+l<N/2$.

Now use the [symmetric massless pair inequality](time-separation.md#from-the-inverse-to-the-overlap-matrix)
and [free tail limit](time-tail.md#size-of-the-free-tail).
The lower bound after squaring is $3/(\pi^2(1+\epsilon)^2)$.
Let $\epsilon$ decrease to zero. This proves the first box.

## Send momentum and cutoff to zero together

Use the [commutator inequality](time-separation.md#from-the-inverse-to-the-overlap-matrix)
with $h(x)=e^{\mathrm i\theta_N x_3}$. After division by two the
squared weight is $1-\cos(\theta_N z_3)$. Retain just the terms of
$A$ with $0<|z_3|\le L=\lfloor R/\log R\rfloor$. Eventually $L<N/2$.
The preceding inverse estimate costs at most a fixed constant times

$$
 |\theta_N|L\sqrt{b\log(e/b)}
 \le|\theta_N|\frac{\sqrt{1+2\log R}}{\log R}
$$

in the weighted root mean square. This uses $b\le R^{-2}$ and
monotonicity of $b\log(e/b)$ for $0<b<1$.

For the free kernel on these slices the weight divided by
$\theta_N^2 z_3^2/2$ differs from one by at most $1/(12\log^2 R)$.
For each sign the [Fourier calculation](time-tail.md#size-of-the-free-tail) gives

$$
n^3\sum_{y\in\mathbb Z^3\ {\rm spatial\ displacements}}3\|K(y,\pm n)\|_{\rm HS}^2
\to\frac3{\pi^2}.
$$

The two signs cancel the factor $1/2$. Divide the resulting harmonic
sum by $\log R$ and use $\log L/\log R\to1$. The finitely many
slices before any fixed threshold give zero in this ratio.
The error divided by $|\theta_N|\sqrt{\log R}$ vanishes. Squaring
proves the second box.

Neither proof treats time separations fixed in physical units or
the renormalized fields of [Step 14](main.tex#L258).
