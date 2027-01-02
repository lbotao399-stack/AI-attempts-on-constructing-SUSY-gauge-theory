# The compact measure with one gluino

## The plaquette law

Let $G$ be a compact Lie group, $H=G^0$ its identity component,
$F=G/H$ the finite group of components, and $d=\dim G$. Multiplication
from the simply connected compact simple factors $S_i$ of the derived
group and the central torus $T=Z(H)^0$ gives

$$
 1\longrightarrow\Gamma\longrightarrow
 \widetilde H=\Big(\prod_i S_i\Big)\times T
 \longrightarrow H\longrightarrow 1 .
$$

The differential is the direct decomposition of the compact Lie algebra.
The image is open and closed in $H$, the kernel discrete and compact,
and conjugating a kernel element gives a constant map on the connected
domain. Thus $\Gamma$ is finite central. Automorphisms preserve $T$ and
lift on the simply connected factors. On $S_i$ take a faithful unitary
representation $L$ and on $T$ a generating family of characters. Close each
choice under the finite diagram or torus action by direct sum, with equal
data on permuted copies. One may keep the defining representation when
its real character and chord are already invariant. Use the inherited
real form $-2\operatorname{Re}\operatorname{tr}_L(XY)$ on skew generators
$X,Y$ in each block. There is one coupling per simple orbit and one for
the torus. This specifies a theory for each group.

Write $l=\dim L$, $b(t)=\exp[-1/(1-t)]$ for $t<1$ and zero otherwise.
On each block use a sufficiently small fixed $r>0$ and probability Haar
measure $dv$. With $\beta=2l/g_0^2$ at positive bare coupling $g_0$,
including also the endpoint $\beta=0$, use

$$
\begin{aligned}
 f(u)&=b(\|1-L(u)\|_{\rm HS}^2/r^2),&
 w(u)&=\int f(v)f(u^{-1}v)\,dv,\\
 W_\beta(u)&=w(u)\exp\left(\frac{\beta}{l}
                       \operatorname{Re}\operatorname{tr}L(u)\right),&
 W(h)&=\sum_{\substack{\gamma\in\Gamma\\\mathrm{counting}}}
                   \widetilde W(\gamma\tilde h)\quad(h\in H),&
 W|_{G\setminus H}&=0 .
\end{aligned}
$$

Here the subscript HS denotes the Hilbert–Schmidt norm, $\widetilde W$
the product over blocks, $\tilde h$ any lift, and counting gives each
element weight one. This is the folded prescription of
[the component sum, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/component_sum.md).
On a finite group it is precisely the indicator of the identity.

Choose the closed $2r$ chords inside one exponential chart, with all
adjoint operator chords at most $1/60$, all logarithms given by the
same Lie algebra logarithm, and any six conjugated corrected faces whose
product is in $\Gamma$ having product one. Also require the cap to be
disjoint from its nonidentity kernel translates and the simple-factor
disk lifts of [the index comparison](index.md) to stay in one sheet.
These are finitely many open conditions at the identity. Compactness,
faithfulness and the local inverse of the exponential give the simultaneous
choice. It is fixed before the box and orders. The convolution has support
in this chord by the triangle inequality. In particular the radius need
not be held fixed as the rank changes. For defining SU(3) the submitted
$r=1/240$ gives the adjoint bound by
$\|uYu^*-Y\|_{\rm HS}\le2\|u-1\|_{\rm op}\|Y\|_{\rm HS}$.

The real character is half the sum of a character and its dual. Positivity
of its Gram matrices, tensor powers and convergence of the exponential
prove positive type of the exponential factor. The other Gram vectors are
the left translates of $f$. Central averaging inserts the orthogonal
projection onto kernel invariants, times $|\Gamma|$. Extension by zero
splits a Gram matrix into coset blocks. Thus $W$ is smooth, central on $G$,
nonnegative, of positive type, inversion invariant and positive near one.
Only gauge positivity follows at this point.

Let $V$ be the site count of the periodic four-torus of even extents
$N_\mu\ge2$, spacing $a$. Integrate all $4V$ positive links with
probability Haar. $U_\mu(x)$ transports from $x+\hat\mu$ to $x$. The
plaquette $P_{\mu\nu}(x)$ is the product in directions
$\mu,\nu,-\mu,-\nu$, $\mu<\nu$, with inverses on reversed edges.
Use $G_\beta=\prod_p W(P_p)$, all $6V$ plaquettes, zero angles, and
the four antiperiodic spin seams. A central probe replaces $P_p$ by
$B_p^{-1}P_p$ for a closed center-valued two-cochain $B$. Its physical
value is one. All internal sectors of $G$ are integrated. First remove
$a$ at fixed equal physical lengths, then let the length grow with compact
physical tests. Antiperiodic temporal gluing is the ordinary thermal
prescription. Periodic gluing computes a supertrace when a transfer
description exists.

## Sign and locality

In the real orthonormal adjoint frame let $T_\mu$ be the forward shift by
$\operatorname{Ad}U_\mu(x)$ times the seam sign. Use the source ordering
$1,2,3,4$ with spin matrices $\gamma_j$ ($j=1,2,3$) of the Euclidean
Weinberg frame and $\gamma_4=i\gamma^0=\left(\begin{smallmatrix}0&I\\ I&0\end{smallmatrix}\right)$. In this section write $\mathrm{chir}$
for their ordered product and $J=\operatorname{diag}(i\sigma_2,i\sigma_2)$
for the real matrix part of spin conjugation. In the original lattice
array convention $C=-J\,\mathrm{chir}$ is the skew matrix in the Berezin
exponent (numerically $-C^{\alpha\beta}$ in the four-spinor frame).
It acts with the color metric. Then

$$
\begin{aligned}
 \mathrm{chir}&=\operatorname{diag}(1,1,-1,-1),&
 J^2&=-1,& \gamma_\mu J&=J\overline{\gamma_\mu},\\
 A_\mu&=1-(T_\mu+T_\mu^*)/2,& B_\mu&=(T_\mu-T_\mu^*)/2,\\
 X&=-1+\sum_{\substack{1\le\mu\le4\\\mathrm{axes}}}
       (A_\mu+\gamma_\mu B_\mu),&
 H_W&=\mathrm{chir}\,X=H_W^*,\\
 D&=(1+\mathrm{chir}\,\operatorname{sign}H_W)/2,&
 D_m&=m+(1-m)D,\quad m\ge0 .
\end{aligned}
$$

Here $B_\mu$ is a shift difference. For distinct axes any signed shifts
commute up to norm $e\le1/60$, by cancellation around the common square,
including across seams. Center phases disappear in the adjoint. With
$L_\mu=1-T_\mu$,

$$
\begin{aligned}
 A_\mu^2-B_\mu^2&=2A_\mu,\\
 A_\mu A_\nu&=\tfrac12 L_\mu^* A_\nu L_\mu+
                 \tfrac12 L_\mu^*[L_\mu,A_\nu],\\
 H_W^2&=X^*X\ \ge\ (1-12e-12e-6e)1\ \ge\tfrac12 1 .
\end{aligned}
$$

The costs are the errors of the twelve ordered $A$ products, twelve
mixed commutators and six $B$ commutators. Each signed projected hop
$(1-\gamma_\mu)T_\mu/2+(1+\gamma_\mu)T_\mu^*/2$ is unitary. Subtracting
four from the scalar three gives $\|H_W\|\le7$.

Use the Legendre polynomials $P_j$ to reduce the required range.
For $b=1/\sqrt2$, $t=(7-b)/(7+b)$ and
$Z=(49+b^2-2H_W^2)/(49-b^2)$, the spectral theorem gives

$$
\begin{aligned}
 H_W^2&=\tfrac14(7+b)^2(1-2tZ+t^2),\quad -1\le Z\le1,\\
 \operatorname{sign}H_W
 &=\frac{2H_W}{7+b}
 \sum_{\substack{j\ge0\\\mathrm{Legendre\ series}}}t^jP_j(Z),\\
 \|D-D^{[k]}\|&\le\tfrac12 t^{k+1}.
\end{aligned}
$$

Here the truncation through $k$ has range $2k+1$. To see the sharper
tail, fix $-1\le x\le1$. The moments of
$z=x+i\sqrt{1-x^2}\cos\theta$ for uniform $\theta\in[0,\pi]$
are $P_j(x)$, since integrating $(1-uz)^{-1}$ gives
$(1-2ux+u^2)^{-1/2}$ by the tangent half-angle substitution.
Differentiate the truncated generating function times its denominator.
The Legendre recurrence cancels every interior power, giving

$$
 \frac{d}{du}\left[\sqrt{1-2ux+u^2}
    \sum_{\substack{0\le j\le k\\\mathrm{Legendre\ series}}}u^jP_j(x)\right]
  =(k+1)u^k\frac{uP_k(x)-P_{k+1}(x)}{\sqrt{1-2ux+u^2}} .
$$

The fraction has modulus at most one, since its numerator averages
$z^k(u-z)$ and $|z|\le1$, $|u-z|^2\le1-2ux+u^2$. Integration from
zero to $t$ proves the bound, attained at both spectral endpoints.
For error at most $10^{-12}$ the previous binomial bound
$49(97/98)^{k+1}$ requires $k=3073$ while this one requires $k=132$.
The guaranteed hop ranges are $6147$ and $265$ respectively.
These are sufficient bounds on the same interval, with no claim of
optimality among polynomials. For distinct sites at graph distance $s$
use $k+1=\lceil(s-1)/2\rceil$, interpreting $k=-1$ as the identity
part alone. The block bound is $\tfrac12 t^{\lceil(s-1)/2\rceil}$.
Multiply off-diagonal estimates by $|1-m|$ for $D_m$. For derivatives
one may instead use the binomial series of $(1-(1-H_W^2/49))^{-1/2}$
divided by seven. On the larger open chord $e<1/50$ each unmarked
power costs at most $1-2/(5\cdot49)$. At derivative order $j$, at most
$j$ powers are hit, with at most a degree-$j$ polynomial in the length
times a fixed constant. This proves smooth convergence there uniformly
in the volume for fixed unit link directions.

For a free momentum $p$ let $h=\sum_{\substack{1\le\mu\le4\\\mathrm{axes}}}
(1-\cos p_\mu)-1$ and $R^2=h^2+|\sin p|^2$. Thus

$$
 D(p)=\tfrac12(1+(h+i\gamma\cdot\sin p)/R),\quad
 D(p)^*D(p)=\tfrac12(1+h/R)1,\qquad
 \lim_{s\to0}sD(sp)^{-1}= -2i\gamma\cdot p/|p|^2\quad(p\ne0).
$$

Only the origin has $\sin p=0$ and $h<0$. No allowed
$p_\mu=(2j+1)\pi/N_\mu$ reaches it. This gives the single free pole
per color in the inherited field $\lambda/(\sqrt2 a^{3/2})$, and
$2D_m(ap)/a\to i\gamma\cdot p+2\rho$ for $m=a\rho$.

## Orientation and saturation

Use $n=4dV$ independent real Grassmann coordinates $\lambda$ in
site, spin, color order, with increasing top monomial integrating to
one. The action in the exponential is $\lambda^T M_m\lambda/2$,
$M_m=CD_m$. The spin identities imply

$$
 D_m J=J\bar D_m,\quad D_m^*=\mathrm{chir}\,D_m\,\mathrm{chir},
 \quad D_m^TC=CD_m,\quad
 M_m^T=-M_m,\quad\bar M_m=J^TM_mJ .
$$

The Pfaffian is real since $\det J=1$. Interchanging the color and spin
axes gives sign $(-1)^{6\binom d2}=1$ per site and
$\operatorname{Pf}C=(-1)^{dV}=1$ on the box. For the unitary
$2D-1$, direct multiplication gives

$$
 D_m^*D_m=m^2+(1-m^2)D^*D,\qquad
 \min(1,m)\le s_i(D_m)\le\max(1,m)
$$

with $s_i$ the singular values. Continuation from $m=1$ fixes the
positive Pfaffian separately at every field for $m>0$ and the
nonnegative value at zero. For the normal $D$, image and kernel are
$C$-orthogonal by the transpose identity, so both restrictions of $C$
are nonsingular. The kernel has even complex dimension $2r$ by
$J$ times conjugation. Consequently $\operatorname{Pf}M_m=m^r p(m)$,
$p(0)>0$. The polynomial also fixes negative masses.

A site transformation $g_x$ has matrix
$Q=\bigoplus_x 1_4\otimes\operatorname{Ad}(g_x)$ and
$\det Q=\prod_x(\det\operatorname{Ad}(g_x))^4=1$ even when a color
orientation reverses. The shifts intertwine, the mass matrix becomes
$QM_mQ^T$ and each row $F_i$ becomes $F_iQ^T$. Intermediate vertex
factors cancel on each path, also in transported sums. This proves
full covariance with no chart restriction.

For ordered odd source variables $\eta_i$ anticommuting with the fields,
put $\xi=F^T\eta$. The coefficient of an ordered list $I$ of $k$ labels in
$P_m=\int d\lambda\,\exp(\lambda^TM_m\lambda/2+\xi^T\lambda)$ is

$$
 (-1)^{k(k-1)/2}
 \sum_{\substack{S\subset\{1,\ldots,n\},\ |S|=k\\\mathrm{coordinate\ subsets}}}
 \epsilon(S,S^c)\det F_{I,S}\ \operatorname{Pf}(M_m)_{S^c,S^c}.
$$

The initial sign moves all external variables to the left. Sorting the
chosen columns gives the determinant and sorting the concatenation into
increasing order gives $\epsilon$. An odd Pfaffian is zero, the empty one
is one. Dual kernel rows saturate the full kernel with nonzero complementary
Pfaffian. Taking all coordinates gives the oriented unit field moment on
every stratum. Multiplication by $\exp(-\xi^TC^{-1}\xi/2)$ subtracts
the prescribed same-site contacts. Its inverse has the opposite sign.
Completing the square when invertible gives the raw exponential
$\exp(\xi^TD_m^{-1}C^{-1}\xi/2)$ after division by the pointwise
Pfaffian. Only the polynomial is used for integration.

## Normalization and differentiation

For bounded gauge multipliers $L$ and bounded gauge-dependent rows use
the single physical functional

$$
 Z_m=\int G_\beta\operatorname{Pf}M_m\,dU,\qquad
 Z_m^{-1}\int L G_\beta P_m\,dU .
$$

The integral is finite by compactness. At the identity $W>0$ and
$D$ is invertible by the four signed momenta. Continuity gives a
positive Haar-open contribution to $Z_0$. The same holds for $m>0$.
No division by a probe sector or a periodic supertrace is needed. The
empty matrix has Pfaffian one. No ultraviolet scalar has been removed.
Every polynomial coefficient of the sign approximations converges
uniformly for bounded rows at fixed cutoff by the norm bound on the sign
tail, so integration and then normalization preserve convergence.

For a left link variation $\partial U_e=XU_e$, $\partial U_e^{-1}=-U_e^{-1}X$
with $X$ a skew generator, write $P$ for any source coefficient. Haar
invariance for smooth tests gives

$$
 0=\int dU\left[(\partial L)G_\beta P+
 L\sum_{\substack{p\ni e\\\mathrm{incident\ faces}}}
 (\partial W(P_p))\prod_{q\ne p}W(P_q)\,P+LG_\beta\partial P\right].
$$

For each lifted term differentiate both the Wilson exponential
with multiplier $\beta\operatorname{Re}\operatorname{tr}(\partial L(u))/l$
(here $L(u)$ is the representation), and the second convolution factor
with variation $-u^{-1}(\partial u)u^{-1}v$. Differentiate all rows and
insert $\lambda^TC(1-m)(\partial D)\lambda/2$ in the original exponential.
The product with its smooth collar extends by zero from the larger
gap neighborhood. There is no boundary distribution.

## One temporary mass for every source

Let $z=Z_0/Z_1\in(0,1]$. For $0\le m\le1$ every principal even
sub-Pfaffian has modulus at most one by compression and squaring.
Its derivative is a sum over unordered slots of a complementary
Pfaffian times an entry of $C(1-D)$ of modulus at most one.
Thus each coefficient of the unweighted coordinate polynomial changes
by at most $m\binom n2$. The same holds for the empty coefficient.
Also $Z_m\ge Z_0$ by the singular-value formula. For each normalized
coordinate measure $\mu_{m,I}$, with the Haar and plaquette factors
included, the two quotient terms therefore give

$$
 \|\mu_{m,I}-\mu_{0,I}\|_{\rm TV}
 \le m\binom n2(z^{-1}+z^{-2}),\qquad
 m=\frac{z^2}{2^n(1+n^2)(1+V)^{n+1}} .
$$

The total variation summed over all subsets is at most $(1+V)^{-n-1}$.
In particular every fixed product with row and multiplier costs polynomial
in the lattice sizes has vanishing difference as $V$ grows. At fixed
positive physical lengths this includes polynomial powers of $1/a$.
The contact conversion adds finitely many pairings at each fixed degree.
For $d=0$ the difference vanishes identically. This choice uses two
original empty integrals before any test is chosen. It compares masses
at the same cutoff. A comparison with sharp spectral projections requires
separate estimates.
