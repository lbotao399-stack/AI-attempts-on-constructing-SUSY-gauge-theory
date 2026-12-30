# Lifting the four accidental zeros without changing flux

This is a finite-operator proof in the [main conventions](README.md).
The [flat classification](bridge.md#4-which-sectors-actually-have-flat-zeros)
and sign branch there are inputs. For the seven nonzero cuts the construction
below avoids the non-effective large-side onset of F/`anchors.md` §2.
All constants here refer to dimensionless lattice operators.

## 1. Statement and links

For each even $N\ge2$, let $V=N^4$ and
$$
 \theta=\pi/N,\quad g=\sin\theta/2,\quad
 \epsilon=2^{-20},\quad t_*=\epsilon g,\quad
 c_*=\epsilon^2/384,\qquad d_*=c_*/N .
$$
For every one of the 36 labels with $h=0$ there is a periodic SU(2)
field $Q$ with the specified corrected faces, satisfying
$$
 \|1-(-1)^{B_p}Q_p\|\le \pi t_* /(2N),\quad
 \|1-Q_e\|\le t_* /2\ \text{off outgoing wraps},\qquad
 \sigma_{\min}(D(Q))\ge d_* .                                      \tag{1}
$$
These assertions use the sheet representative of $B$ in §4 of the
bridge. For a cohomologous background translate the links by matching signs.
The small off-wrap link assertion is in the chosen sheet gauge only.
The estimates on corrected faces and the spectrum persist under that
translation. All plaquette norms are fundamental operator chords.

For $b=0$ take all links one. For a nonzero rank-two class outside the
seven cuts use its flat quaternion representative. Every color has an
AP axis, so §3 of the bridge applies with $\delta=2$.

For a nonconstant cut partition the four directions into $L,R$ with
$\ell=|L|\in\{1,2\}$ and $|R|\ge2$. Start with links $Q^0$ that are
one except for $I=-i\sigma_1$ on outgoing $L$ wraps and $J=-i\sigma_2$
on $R$ wraps. Precisely the double wraps across the partition have a
negative face. Choose distinct $a,b'\in R$. Put
$$
 k_\mu=\theta\,1_{\mu\in L},\quad f_a(x)=\cos(k\cdot x),\quad
 f_{b'}(x)=\sin(k\cdot x),\quad f_\mu=0\ \text{otherwise},
 \qquad Q_\mu(t,x)=\exp(Jt f_\mu(x)/2)\,Q^0_\mu(x).
$$
Use the representatives $0,\ldots,N-1$ and periodic link indexing. The
gauge links have **no added fermion signs**. The four AP spin seams stay
in the shifts. The generator $J$ commutes with every $R$ wrap. In moving
a rotation across an $L$ wrap, conjugation by $I$ negates $J$, exactly
the sign gained by $f$ on continuation by $N$ in an $L$ direction.
Consequently the corrected $L$–$R$ faces have rotation angle parameter
$\pm t(f_\mu(x+\hat\nu)-f_\mu(x))/2$ about $J$ on the continued coordinates,
$\nu\in L$, $\mu\in R$. Both other face types are identity. The difference
has magnitude at most $\theta$ by the mean-value theorem. This proves
the first two bounds at $t=t_*$ and places the field in the positive
collar. A nonconstant profile gives nontrivial corrected curvature.

## 2. The only first-order couplings

Work in counting-measure Hilbert norm. Write
$A=H_0$, $H=\Gamma A$, $\mathcal R=(A^\dagger A)^{1/2}$,
$U=A\mathcal R^{-1}=\Gamma\,\mathrm{sign}(H)$, $D=(1+U)/2$.
Here $U$ is the polar unitary of the Wilson operator. Subscripts on
matrices below denote Taylor coefficients, including the factorial.
At $t=0$ color $e_3$ is periodic in all axes, color $e_1$ is AP exactly
in $L$ and color $e_2$ is AP exactly in $R$. Let $P$ be the orthogonal
projection on the four constant $e_3$ spin states, each with constant
site factor $V^{-1/2}$, and $Q_c=1-P$. These are spectral blocks at zero.
On $P$, $A_0=U_0=-1$ and $\mathcal R_0=1$.

The complementary flat singular gap is at least $g$. Indeed a nonzero
momentum has an axis $|1-z|\ge2\sin(\theta/2)$ in these signed meshes.
For $w<0$ use $v\ge|1-z|^2/4$ and $\sin(\theta/2)\ge g$.
For $w\ge0$ use $v\ge1/2$.

On colors $e_3,e_1$ the transverse combined wraps are identity.
Multiplication by $\exp(Jtf_\mu/2)$ acts in this plane as
$\exp(t f_\mu L_2)$ with $L_2 e_3=e_1$ and $L_2 e_1=-e_3$.
Profiles do not depend on the transverse coordinates. On states constant
in those coordinates the first Wilson variation in axis $\mu=a,b'$
is $\gamma_\mu f_\mu L_2$, since the backward variation is the negative
of the forward one. The quadratic variation is
$-f_\mu^2 L_2^2/2$ there. Transverse translations preserve transverse
momenta in this plane, and $e_2$ decouples. Thus $A_{1,PP}=0$,
$A_{2,PP}=1/2$, and the only nonzero first-order blocks from or to $P$
are the two $e_1$ waves $qk$, $q=\pm1$ (distinct even at $N=2$).
Writing $X_q=A_{1,Pq}$, $Y_q=A_{1,qP}$ gives
$$
 Y_q=(\gamma_a-qi\gamma_{b'})/2,\quad X_q=-Y_q^\dagger,\quad
 G=\sum_{\mu\in L}\gamma_\mu\sin\theta,\quad
 w=-1+\ell(1-\cos\theta),\quad r=\sqrt{w^2+\ell\sin^2\theta},
 \quad u_q=U_{0,qq}=(w+qiG)/r .
$$
The wave convention is $\exp(i p\cdot x)$ with the link acting from
$x+\hat\mu$ back to $x$. All other modes remain in $Q_c$ throughout.
Only the first variation of the coupling is sparse.

## 3. Quadratic Schur coefficient

Use $S=D_{PP}-D_{P Q_c}D_{Q_c Q_c}^{-1}D_{Q_c P}$ near zero.
The inverse exists there by the complementary gap. All expansions are
analytic as justified in §4. At zero both $S$ and its first derivative
vanish. In fact the polar equations $A=U\mathcal R$ and
$\mathcal R^2=A^\dagger A$ imply
$$
 \mathcal R_{1,qP}=\frac{(1+r u_q^\dagger)Y_q}{1+r},\qquad
 U_{1,qP}=\frac{(1-u_q)Y_q}{1+r},\qquad
 U_{1,Pq}=\frac{X_q(1-u_q)}{1+r},\qquad U_{1,PP}=0 .
$$
For example the first formula follows by dividing the $qP$ block of
$A_0^\dagger A_1+A_1^\dagger A_0$ by $r+1$. The remaining formulas
follow by differentiating the polar product. This also shows that all
other first-order couplings to $P$ vanish. At second order,
$$
 U_{2,PP}=A_{2,PP}+\mathcal R_{2,PP}
               -\sum_q U_{1,Pq}\mathcal R_{1,qP}.
$$

For real $t$, $2S-1_P$ is unitary. To see this apply $U$ to
$(v,-(1+U_{Q_c Q_c})^{-1}U_{Q_c P}v)$. Its second component is negated
and its first is $(2S-1_P)v$, which proves norm preservation. Since
$S_0=S_1=0$, $S_2$ is skew-Hermitian. Compute twice this coefficient
from $U_{2,PP}-\sum_q U_{1,Pq}(1+u_q)^{-1}U_{1,qP}$ by taking the
skew part. Both $A_{2,PP}$ and $\mathcal R_{2,PP}$ are Hermitian.
What remains before taking the skew part is
$$
 -\sum_q\frac{X_q}{(1+r)^2}
 \left[2\frac{1-u_q}{1+u_q}+r(u_q^\dagger-1)\right]Y_q .
$$
Here $(1-u_q)/(1+u_q)=-qiG/(r+w)$, with $r+w>0$ because $G^2>0$.
The real scalar part in brackets gives a Hermitian product since
$X_q=-Y_q^\dagger$. For the other part, anticommutation gives
$\sum_q X_q(qiG)Y_q=G\gamma_a\gamma_{b'}$. Hence
$$
 S_2=\frac{1+2/(r+w)}{2(1+r)^2}\,G\gamma_a\gamma_{b'},\qquad
 S_2^\dagger S_2=\lambda^2 1,\qquad
 \lambda=\frac{\sqrt\ell\sin\theta\, [1+2/(r+w)]}{2(1+r)^2}.          \tag{2}
$$
The factor $1/2$ here is essential for the source normalization.
`check_flat.py` recomputes the whole coefficient, including its
Hermitian part, using the quadratic equation for $\mathcal R_2$
and polynomial reduction by $r^2-w^2-\ell\sin^2\theta$.

For $c=1-\cos\theta$ one has $0<c\le\sin^2\theta$ and
$r^2=1+\ell(\ell-1)c^2$. Thus $r-1\le c^2$, $r+w\le3\sin^2\theta$,
$(1+r)^2\le(1+\sqrt3)^2<8$. Formula (2) gives
$\lambda\ge1/(24\sin\theta)=1/(48g)$.

## 4. Explicit finite perturbation radius

Take $\rho=g/16$. For complex $z$ analytically continue the forward
rotations and use **inverse** backward transports. Adjoint conjugation
of complex $z$ would spoil analyticity. There are two affected directions,
with one forward and one reverse spin projection each, of norm one.
Thus on $|z|\le\rho$,
$$
 \|H(z)-H(0)\|\le4(e^{|z|}-1)\le8|z|=:\delta\le g/2\le1/4 .
$$
The flat resolvent norm at $iy$ is at most $(1+y^2)^{-1/2}$.
A Neumann series and the resolvent identity bound the resolvent
difference there by $\delta/[(1-\delta)(1+y^2)]$.
Use $D(0)$ plus $\Gamma/(2\pi)$ times the integral over real $y$
of $(H(z)-iy)^{-1}-(H(0)-iy)^{-1}$. This defines a holomorphic continuation
through the disk by the integrable bound. For real arguments it gives
the half-overlap by spectral diagonalization and the scalar symmetric
integral of $(x-iy)^{-1}$, equal to $\pi\operatorname{sign}(x)$.
Consequently
$$
 \|D(z)-D(0)\|\le\delta/[2(1-\delta)]\le g/2 .
$$
This proves $\|D_{Q_c Q_c}^{-1}\|\le2/g$ there, and
$\|S(z)\|\le g/2+(g/2)^2(2/g)=g$. Cauchy's estimate gives, for
$0\le t\le\rho/2$,
$$
 \|S(t)-t^2 S_2\|\le 2g(t/\rho)^3.
$$
At $t=t_*$ this is at most $\lambda t_*^2/2$, since
$2(16\epsilon)^3<\epsilon^2/96$. In the block factorization of $D$
into unit upper triangular, diagonal $(S,D_{Q_c Q_c})$ and unit lower
triangular factors, the off-diagonal factors have norm at most one
by the same bounds. Each triangular inverse therefore costs at most two.
We obtain
$$
 \sigma_{\min}(D)\ge\tfrac18\min(g,\lambda t_*^2)
 \ge c_* g\ge c_*/N,
$$
using $\sin(\pi/N)\ge2/N$. This proves (1). No asymptotic choice of
$t$ or continuum limit enters the argument.

A further consequence is $\#\{j:\sigma_j(D)\le u\}\le C V u^4$
for $u>0$ at these anchors. At the flat field the count is at most
$C_0(1+Nu)^4$ by §3 of the bridge (for $u<1/\sqrt2$ each chord
is at most $2u$, and otherwise use the total dimension). Perturbation
shifts singular values by at most $g/2=O(1/N)$, and the count vanishes
below $c_*/N$. This is a statement about these reference fields alone.

## 5. Undivided coefficient and ordered source rows

Let $p_m(t)=\operatorname{Pf}(CD_m(Q(t)))$ and
$B_2=[m^2]p_m(0)>0$. The positivity follows directly from the flat
product and exactly one four-spin zero block. In the original orientation
use a real orthogonal basis beginning with the normalized constant
$e_3$ columns in spin order, and choose the complementary basis to give
total determinant $+1$. The constant subspace reduces $C$, with
$C_P$ the spin matrix of Pfaffian $-1$. For the ordered rows
$\xi_s=V^{-1/2}\sum_x\lambda_{x,s,3}$ the **pointwise** insertion at the
flat field is therefore
$$
 \int [d\lambda]\ \xi_1\xi_2\xi_3\xi_4
             \exp(\lambda^t C D(0)\lambda/2)
       =\operatorname{Pf}(C_{Q_c}D_{Q_c Q_c}(0))=-B_2 .              \tag{3}
$$
Indeed replacing the four inserted variables by the top term of the
zero-block massive exponential contributes $m^2\operatorname{Pf}(C_P)$.
Fewer than four linear rows vanish at that field. These are diagnostic
rows in this gauge. Transport them under a gauge or seam change. They
are not an assertion of a nonzero gauge-averaged charged source.

The global color rotation $\operatorname{Ad}(I)$ commutes with the
unperturbed represented holonomies, negates the perturbation generator
and has determinant one. It acts by a scalar on $P$, so $S(t)$ is even.
The complementary determinant is also even. Since (2) anticommutes with
$\Gamma$, its eigenvalues are $+i\lambda,-i\lambda$ twice each.
Using $\det D(t)=\det D_{Q_c Q_c}(t)\det S(t)$ and
$\det D_{Q_c Q_c}(0)=B_2^2$, the fixed positive Pfaffian branch gives
$$
 p_0(t)=\lambda^2 t^4 B_2+O_N(t^6).                                \tag{4}
$$
More generally for fixed real $\mu\ge0$ the Schur matrix of
$D_{\mu t^2}(t)$ is $t^2(\mu 1+S_2)+O_{N,\mu}(t^4)$ by joint analyticity,
evenness and the exact flat mass block. Thus
$p_{\mu t^2}(t)=t^4(\mu^2+\lambda^2)B_2+O_{N,\mu}(t^6)$.
This identifies two terms of the **same** polynomial near the kernel.
Equation (1) at exactly zero mass was proved independently of this expansion.

## 6. What the original integral gains

For a flat gapped label §3 gives $p_0\ge2^{-9V+6N^3}$. At a cut,
two gapped colors give product at least $2^{-6V+4N^3}$. In the periodic
color group the nonorigin momenta by their first nontrivial component.
For each fixed suffix the product of $|1-z|^2$ over $z^N=1,z\ne1$
is $N^2$, by differentiating $z^N-1$ at 1. Thus this color contributes
at least $2^{-3(V-1)}$ after omitting the origin. At $t_*$ all singular
values past the first four keep at least half their flat values by §4.
The four lifted slots contribute at least $d_*^2$ to the Pfaffian,
using the square root of the singular product with the original sign.
It follows for all 36 chosen anchors that
$$
 p_0(Q)\ge d_*^2\,2^{-15V+4N^3+5}.                                 \tag{5}
$$

Take every fundamental link within $\Delta=d_*/32$ of its anchor.
A corrected face is within $\pi t_*/(2N)+4\Delta<1/960$ of identity.
Each represented hop changes by at most $2\Delta$ by the adjoint action
on traceless matrices, so $\|\Delta H\|\le16\Delta$. The Wilson gap
$H^2\ge1/2$ holds at both endpoints by the original plaquette bound
(represented chord at most $1/60$ on the admitted support,
`Lattice/Frame.lean` 90–124 and `Operator/Gap.lean` 199–235).
Integrating the two resolvents as above gives
$\|\Delta D\|\le8\sqrt2\Delta<d_*/2$. Hence (5) on the ball loses at
most another factor $2^{-6V}$.

Use exactly A/`quantitative_normalization.md` 32–132. Haar translation
gives probability at least $(\Delta^3/24)^{4V}$. The original $1/240$
bump convolution over a $1/960$ internal ball costs at most $8/3$ in
the exponential, and $\operatorname{Tr}U_p^{\rm corr}\ge2-960^{-2}$.
For $\beta\ge0$ and theta zero the remaining integrand is nonnegative
by the global spectral mass proof in A/`spectral_mass.md` §2.
The actual undivided massless vacuum in each even label therefore satisfies
$$
 Z_{B,0}\ \ge\
 (\Delta^3/24)^{4V}\ d_*^2 2^{-21V+4N^3+5}
 \left[\frac{\exp(\beta(1-1/(2\cdot960^2))-8/3)}
             {24\cdot960^3}\right]^{6V}>0 .                        \tag{6}
$$
This finite positivity uses a specific neighborhood and pointwise sign
control on the entire support. Zero-mode fields still contribute to
undivided source coefficients. In odd labels the original massless
vacuum is zero, and no quotient by that number occurs. The price in (6)
does not control a finite physical relative weight, a cutoff-uniform
ratio, or the donor's partner comparison.
