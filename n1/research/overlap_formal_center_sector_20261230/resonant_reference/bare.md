# An exact bare-band check beyond the pole approximation

Use the signed shifts, cuts, axes, gamma matrices and tents of
[block §§1–4](block.md), now at $M=1$ with $C^\circ=0$.
For every $n\in32\mathbb N_{>0}$ there is a strictly positive
coefficient of $t_1t_2t_3t_4$ in the Taylor series of the **actual**
bare Majorana overlap divided by $A_*$. Its value for $m=1$ is
$n^2\mu^4$. For $m=2$ it is at least $n^2\mu^4/8$. These are
statements at the flat configuration about its four separated
variations. Equation (16) needs the width-independent analysis
and the integrated likelihood argument in addition.

## 1. Exact quadratic block

Let $q$ run over the one-dimensional AP frequencies, take the
normalized Fourier coefficients $\hat F_q,\hat G_q$, and put
$U_q=A\hat F_q+B'\hat G_q$. In this section $U_q$ denotes a spin
matrix. Define
$$
 u=1-\cos q,\quad k=-1+mu,\quad
 r=\sqrt{k^2+m\sin^2 q}=\sqrt{1+m(m-1)u^2},\qquad
 a_q=(1+k/r)/2,\quad X_q=-iT_{-+}\sin q/(r+k).
$$
The free Wilson projection $P_q$ at momentum $qv$ has blocks
$a_q, a_q X_q^\dagger, a_q X_q, 1-a_q$ in row order. Let $H$
be Hermitian Wilson and $P$ its positive projection, with
subscripts 1 and 2 denoting Taylor parts as in (5). From a
constant color-3 wave, $H_1(q,0)=\Gamma U_q$ in color 1.
The reverse vertex is $-\Gamma U_q^\dagger$. Indeed the
transverse forward and backward first variations have opposite
signs, and the Wilson scalar drops out because the profiles
are constant along these two axes. There are no other channels
touching a constant in first order. The returning second variation
of $H$ preserves chirality, since it comes from the Wilson scalar.

The first derivative of the projector follows by differentiating
$P^2=P$ and $[H,P]=0$. Positive-negative blocks use the inverse
energy difference $(1+r)^{-1}$. Thus
$$
 P_1(q,0)P_-=\frac{(1-P_q)U_q P_-}{1+r},\qquad
 P_+P_1(0,q)=-\frac{P_+ U_q^\dagger P_q}{1+r}.
$$
At the two constant spin spaces the unperturbed Hermitian
matrix is $-\Gamma$. Its commutator in the upper-right block is
multiplication by $-2$. Therefore
$$
 (P_2)_{+-}(0,0)=
 \tfrac12[H_1,P_1]_{+-}(0,0)
 =\sum_q (U_q^\dagger)_{+-}\,\frac{a_q X_q}{1+r}\,(U_q)_{+-}.
$$
The first equality uses the zero upper-right block of $H_2$.
Subtracting the two first-order vertices of the occupied map in
(5) adds $X_q(1-a_q)/(1+r)^2$ between the same two spin factors,
using $Y_q=(1,X_q)^T$ on this mode. Consequently the exact
quadratic block uses the scalar multiplier
$$
 X_q\frac{1+r a_q}{(1+r)^2}
   =T_{-+}h_m(q),\qquad
 h_m(q)=-i\frac{\sin q}{r+k}
                 \frac{1+(r+k)/2}{(1+r)^2}.                        \tag{17}
$$
This also recovers the mass-one transverse coefficient in
Flat/deformation (2). There is one power of the polar denominator
$r+k$ before cancellation. The AP mesh avoids zero. The scalar
operator $h_m$ on the one-dimensional AP circle is real skew since
the multiplier is imaginary and odd. Thus the terms with a single
transverse direction vanish and the answer is
$(ATB')_{+-}\,2\overline{F h_m G}$ using the site mean.

## 2. Uniform sign of four cross terms

The leading skew multiplier is
$h_m^0(q)=-i\cot(q/2)/(4m)$, corresponding to
$(\partial^{-1}+1/2)/(2m)$. For $m=1$ the exact correction
$h_1-h_1^0=-i\sin(q)/8$ is a nearest-neighbor skew difference.
It vanishes between these separated tents. For $m=2$,
$r+k=2u(1+u/(r+1))$ and
$$
 h_2(q)=\frac{-i\sin q}{2u}B(u),\qquad
 B(u)=\frac{1-u/(r+1+u)+u}{(1+r)^2}.
$$
Set $w=u/(r+1)$ so $0<w\le1/2$ by $r^2=1+2u^2$ and $u\le2$.
Then $u=2w/(1-2w^2)$ and direct simplification gives
$$
 B=\frac{(1-2w^2)(1+2w)}{4(1+w)},\qquad
 h_2-h_2^0=-i\sin q\,\frac{(1-2w^2)(1-2w-4w^2)}{16(1+w)} .
$$
The decreasing factor $1-2w-4w^2$ runs from $1$ to $-1$.
This gives $\|h_2-h_2^0\|\le1/16$.

For $i=1,2$ and $j=3,4$ write
$c_{ij}=-2\overline{f_i h_m f_j}$. The leading value by (7) is
$n\mu^2/(2m)$. For $m=2$ each error is at most $\mu/8$ by
Cauchy–Schwarz and $0\le f_i\le1$ on the representative interval.
Since $n\mu\ge1$, each $c_{ij}$ is at least one half of its
leading value. For $m=1$ the leading value is exact.
By (4)–(5) the desired fourth-order coefficient comes solely from
the determinant of the quadratic block, since the other two
determinant factors have constant term one. It equals
$$
                  2m(c_{13}c_{24}+c_{14}c_{23}).
$$
This proves both claims, retaining the nonprincipal harmonics and
the positive sign branch. It does not substitute a Dirac determinant
or a gap for actual gauge samples.

## 3. Exponential accuracy for the two-axis cuts

There is a stronger error estimate for these particular supports.
Write $e=h_2-h_2^0$. The last multiplier also reads
$$
 e(q)=\frac{-i\sin q\,(1-2w-4w^2)}{8(1+r+u)} .
$$
For $|\operatorname{Im} q|\le\log(7/4)$ one has
$|\operatorname{Im}u|\le33/56$,
$\operatorname{Re}u\ge-9/56$ and
$\operatorname{Re}(1+2u^2)\ge 1-2(33/56)^2>1/4$.
Use the analytic positive branch, with $\operatorname{Re}r>1/2$.
Then $|w|^2=|(r-1)/(2(r+1))|<1/2$ and
$|e|\le65(3+\sqrt2)/600<1/2$. The infinite-line Fourier
coefficients are bounded by $(4/7)^{|l|}/2$ by shifting the
integration line. On the AP mesh periodize them with the image
sign. At circular distance at least $D=3n/16+2$ the absolute
matrix entry is bounded by
$$
 \frac{(4/7)^D+(4/7)^{n-D}}{2(1-(4/7)^n)}.
$$
Indeed for distance $d'\le n/2$ the two geometric tails starting
at $d', n-d'$ have decreasing combined bound as $d'$ increases.
All pairs of nonzero sites of different tents have the required
distance. Since the tent sums are $n\mu$, the relative change in
each cross coefficient is at most
$$
 \frac{4[(4/7)^D+(4/7)^{n-D}]}{1-(4/7)^n}<\frac1{20}.
$$
The last inequality holds already at $n=32$ and improves thereafter.
Thus for $m=2$ the coefficient is
$n^2\mu^4(1/2+O((4/7)^{3n/16}))$, and at least
$361n^2\mu^4/800$ for the whole stated family. These improvements
use the bare multiplier only.
