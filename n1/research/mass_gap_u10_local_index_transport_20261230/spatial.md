# Consequence on the positive sea at moving distances

This application uses additional, explicitly stated
estimates for **two distinguished microscopic sources**.
The wave bounds of [Disk](disk.md) alone do not imply
those estimates. All integrals in the conclusion are
on the original positive massive law at fixed period
$d$. We use no retained observer tilt.

Let $D$ be the massless overlap operator. Put
$K=(1-D)(m+(1-m)D)^{-1}$ and let $r(x,y)$ be periodic
Euclidean distance in physical units. Write $a=a_N$,
$\beta=\beta_N$, $\rho=m/a$. For $a\le\ell\le d$ put
$$
 w_\ell(x,y)=\min(1,r(x,y)^2/\ell^2),
 \qquad X_\ell=1+\log(d/\ell).
$$
Assume the inputs for the [index estimate](probability.md),
the smaller-mass tests in [Sectors](sectors.md), and the
original designated-root and two-source estimates in
[Profiles](profiles.md). For any fixed $0<\epsilon<1$,
using the margins specified there, we obtain
$$
 a^2 \mathbb E_{\pi_m}\sum_{x,y} w_\ell(x,y)
                     \|K(x,y)\|_{\rm HS}^2
 \ \le\ C_{\epsilon,d}\,\beta^2 \ell^{-2}
                         X_\ell^{-1+\epsilon},\qquad 0<m\le M.
                                                               \tag{58}
$$
The constants here and below can also depend on the
fixed lower levels and fitted data. At $\ell=a^\kappa$
for fixed $0<\kappa<1$ this gives
$O_{\epsilon,d,\kappa}(\beta^{1+\epsilon} a^{2-2\kappa})$
for the expected **unscaled** weighted inverse square
per native site, since there are $(d/a)^4$ sites.

We give a second conclusion on the signed density
and a filter consequence in [Spectral](spectral.md).
The shift from the earlier [massless moving comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source59_20261230/U13/U13-actual-moving-spatial-quadratic-partition-massless-opposite-far-inverse-density-dec30.md)
matters here. At $m>0$ a disconnected term survives on
each gauge field. We keep its signed spatial variance
on the left, and bound the actual total index term on
the right.

## 1. A positive sum from an axial Hessian

Use the conventions of the
[original spatial identity, (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source39_20261230/U13/U13-actual-smooth-spatial-axial-connected-quadratic-shell-pressure-source-dec30.md).
The microscopic chiral pair masses at site $x$ of sign
$\sigma$ are varied to $a(\rho+\sigma u f(x)+\sigma v g(x))$.
Let $H(f,g)$ denote $\partial_u\partial_v\log Z$ at
zero added sources. The derivatives use the physical
microscopic polynomial with its actual contacts. Let
$$
 d_x=\frac m2\operatorname{tr}
          \big(\Gamma(KK^*)(x,x)\big),\qquad
 D_f=\sum_x f(x)d_x .
$$
Here $\Gamma$ is chirality. Each $d_x$ is real and
$D_1=\nu/(2m)$. For a pair $c,s$ of smooth real
profiles with $c^2+s^2=1$ put
$w=1-c(x)c(y)-s(x)s(y)$. In particular $w(x,x)=0$.
Then
$$
 \begin{aligned}
 &\frac{a^2}{2}\mathbb E\sum_{x,y}w(x,y)\|K(x,y)\|_{\rm HS}^2
       + a^2(\operatorname{Var}D_c+\operatorname{Var}D_s)\\
 &\hspace{13mm}=-H(1,1)+H(c,c)+H(s,s)
                         + a^2\operatorname{Var}D_1 .
 \end{aligned}                                             \tag{59}
$$
Indeed the undivided distinct-site identity gives
$-\|K(x,y)\|_{\rm HS}^2/2+d_xd_y$ for the divided second
derivative before the two factors of $a$. In the
logarithm the product of the two first derivatives is
subtracted, giving covariance. Summing against $w$
cancels every diagonal term, including the same-site
contacts even when they are nonzero. The quadratic
form of the covariance is
$\operatorname{Var}D_1-\operatorname{Var}D_c-
\operatorname{Var}D_s$. This proves (59) without
requiring vanishing of a first derivative. In particular
both spatial variances on the left have the good sign.

We need $a^2\operatorname{Var}D_1\le C\beta^2$ throughout
the interval. At the physical mass this follows from
(22). For uniformity first take $u=(m/M)^2\le1/2$.
By (44), $|\nu|\in4\mathbb N$ and the tail sum for a
square,
$$
 \mathbb E\nu^2
  \le 16 C\sum_{k\ge1}(2k-1)u^k\le C' u .
$$
On $1/2\le u\le1$ take the two real evaluations at
$\pm h_*$ in (41). The disk covers these by its
choice of radius. Each real coefficient in
$\mathcal B$ is bounded by [Sectors §1](sectors.md)
and the residual is bounded. Hence
$\mathbb E\exp(h_*|\nu|/2)\le C$, giving the same
second moment bound after increasing $C'$. Inserting
$M=a\kappa_{\rm probe}/\beta$ proves the assertion.
The use of the proper integer spacing in the first
range is essential.

## 2. A finite average of two-profile tests

Take $c(x)=\cos(2\pi k x_i/d)$,
$s(x)=\sin(2\pi k x_i/d)$ for each coordinate $i$
and $1\le k\le h=\lfloor d/\ell\rfloor$. Each calculation
has **two** varying profiles. Only after estimating
the Hessian difference do we average with weight
$1/(4h)$. By [the profile calculation](profiles.md)
the absolute value of the Hessian combination is at
most $C_{\epsilon,d}\beta^2\ell^{-2}X_\ell^{-1+\epsilon}$.
This bound also absorbs the index term since
$\ell^2 X_\ell^{1-\epsilon}$ is bounded.

For completeness, if $v\in[0,1/2]$ is the periodic
coordinate difference divided by $d$, set
$$
 B_h(v)=h^{-1}\sum_{k=1}^h(1-\cos(2\pi k v)).
$$
When $hv\le1/2$ each summand is at least $8k^2v^2$
by concavity of sine on the first quadrant. When
$1/2<hv<1$, use just the first $\lfloor h/2\rfloor$
terms. Here $h\ge2$, so there are at least $h/3$
such terms. The sum of the first $n$ squares is at
least $n^3/3$. When $hv\ge1$, the absolute value of
the mean of the phases is at most
$1/(h\sin(\pi v))\le1/(2hv)$. Thus in all cases
$$
 B_h(v)\ge (8/81)\min(1,h^2 v^2).
$$
One coordinate has difference at least $r(x,y)/2$
and $h\ge d/(2\ell)$. The averaged weight in (59)
is at least $w_\ell/648$. This yields (58).
Aliased frequencies are allowed. They cause no
problem in the finite geometric sum.

This proof never needs a bound on the Hessian of a
single varying profile before cancellation. It also
does not send a growing number of simultaneous names
through the terminal evaluation.
