# SU(3) on the specified microscopic measure

## Bare input

Use the [migration clauses](../su3-migration.tsv) from
[the submission](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/CONTRACT.md).
Here the connected covering is the defining $SU(3)$ itself,
$\Gamma=1$, $l=3$, $d=8$. The center probe is external.
In [the compact law](finite.md) **fix** $r=1/240$. There is no
integration over center backgrounds. The eigenspaces of a unitary
with chord at most $1/120$ give principal eigenangles of absolute
value at most $2\arcsin(1/240)$. Their sum is zero since it belongs
to $2\pi\mathbb Z$ and has absolute value below $2\pi$. Differences
of angles give the principal adjoint logarithm, and the operator
chord of the adjoint is at most $1/60$. The kernel of the adjoint
has nonidentity operator distance $\sqrt3$ downstairs in the
defining matrix. On the interpolating disk of [the index](index.md)
the adjoint action has chord at most $1/40$. The principal
logarithm consequently has norm at most $2\arcsin(1/80)$ there.
Its traceless skew lift has every eigenangle bounded by the same
number, since the largest angle difference is the adjoint norm
of the logarithm. This fixes the sheet throughout.

For skew generators $T_i=-it^i$ with $t^i$ the ordered Gell-Mann
matrices divided by two, the metric is $-2\operatorname{tr}(XY)$.
Thus the eight $T_i$ are orthonormal. The Wilson part is exactly

$$
 \exp\left(6\beta V-g_0^{-2}
 \sum_{\substack{p\\\mathrm{faces}}}\|1-P_p\|_{\rm HS}^2\right),
 \qquad \beta=6/g_0^2.
$$

The retained convolution at $\beta=0$ has
$0<w(1)=\int f(v)^2\,dv\le e^{-2}$, including its constant.
The exponent acts on $32V$ Grassmann variables in site, spin,
color order. Exchange of the four spin and eight color orders
has sign $(-1)^{6\cdot28}=1$ per site. In spin order the two
skew blocks of $C$ have Pfaffians $-1,1$, giving $(-1)^{8V}=1$.
The color determinant is one, and the paired singular factors
of [finite](finite.md) continue this orientation even when the
support has more than one component. The sign, pole and contact
calculation uses the full adjoint chord, with no assumption on
the root values of a holonomy.

Take $z=e^{2\pi i/3}$ and integral lifts $b_{ij}$ of the six
oriented probe periods, $B_p=z^{b_p}$. The coweight
$\operatorname{diag}(1,1,-2)/3$ exponentiates to $z1$ with $2\pi i$,
and has basic square $2/3$. On the reference with correction
$B^{-1}$ the periods have the opposite signs, so the bilinear
answer is unchanged. With
$q=b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}$,

$$
 \nu\equiv -6(2/3)q\equiv 2q\pmod 6,\qquad
 e^{i\pi\nu/3}=z^q .
$$

For existence,
a smooth line with **negative** periods $-b_{ij}$ plus two unit
lines has determinant periods $-b_{ij}$. Take cubic roots of
the determinant of each link and divide the links by them.
The product of the roots **around** each face equals its small
principal determinant root times a center factor. The product
of these factors on a two-torus is $z^{b_{ij}}$ since the small
roots multiply to $z^{-b_{ij}}$. Division produces the inverse
center factors on the corrected special-unitary links. To obtain
the prescribed probe $B$ take the dual line, of periods $+b_{ij}$.
Changing the edge roots now realizes every representative.
The small factors enter the open collar at sufficiently fine spacing.
This verifies existence, and the refinement calculation of
[index](index.md) gives the same answer even on noncommuting
backgrounds. The two unit complementary periods give $z$.
At vacuum the exact source charge is a multiple of six. In
particular an isolated kernel of dimension two is impossible.
There is no division by a twisted vacuum.

## Physical blocks and the lower bound

Use the [centered transports](block.md) throughout this assessment,
including the outer paths in marked observations. This is a change
of the auxiliary observations in the old submission. The original
fermion and link insertions are unchanged. Each row of $Q$ has
squared Euclidean norm $81/81=1$. The actual path error satisfies
$14/60^2<1/256$ after squaring. The [lower bound](lift.md)
$1/95$ applies to the entire $32V$ array. The determinant contour
uses the same $1/60$ and each fine spin-color trace costs at most
32 times its operator bound per site. In particular the rank
of $P$ is $32V/81$ and the corresponding noise integral has
normalizer $3^{-16V/81}$. Each signed derivative and each
retained contact is taken before dropping any coordinate.

With $N_*$ the largest extent let
$\delta=\min(1/3840,1/(512N_*))$. Put
$p(t)=(1+\lceil12/t\rceil)^{-18}$. The [link balls](regulator.md)
give

$$
 Z_0/Z_1\ge (4N_*)^{-16V}p(\delta)^{4V}
 [p(1/960)e^{-8/3-8\beta\delta^2/3}]^{6V}.
$$

This covers the $2^4$ box as well. The Lipschitz terms include
$F_iD_m$, a varying contact coefficient and the top wedge.
For reflected words each full row is in the 32-component
site space. The common volume-independent exterior estimate
at $m\ge\mu>0$ uses the Euclidean row norm. Converting each
color block to an absolute sum costs at most $\sqrt8$. The
projective norm itself needs no such factor. Its microscopic
exponential bound has vacuum factor $2^{16V}$, Wilson factor
$W_{\max}^{6V}$ and quadratic cost $64V K_m$ in the exponent.

## Octet current

With these generators the skew clover projection is
$Y\mapsto Y-\operatorname{tr}(Y)1/3$. Both the clover and its
variation use this subtraction. The highest adjoint weight has
two nonzero Dynkin labels. Thus the [two cubic tensors](channels.md)
are exhausted by the bracket and the polarization of
$i\operatorname{tr}(X^3)$. The latter takes value $-6$ on
$X=i\operatorname{diag}(1,1,-2)$, and changes sign under
$X\mapsto-X^T$. It remains an independent external channel.
The bracket spinor ranks at axial order six in the five shape
rows are $3,2,1,1,0$ and the quotient ranks are $14,7,3,2,0$.
For the even current complex conjugation removes the symmetric
channel after projection. At nonzero mass the order-two list
and both mass spurions are required.

In [the Ward calculation](ward.md) the force coefficient is
$3/\beta$ and the Wilson derivative of the real trace carries
$\beta/3$. The identity with unconverted weight makes sense
also at $\beta=0$ before canonical coupling conversion. The
coincident matrix norm is bounded by $96/240^2=1/600$.
The differentiated two-minor test can use
$\operatorname{ad}T_3$ on $T_1,T_2$. Since
$[T_3,T_2]=-T_1$, its row-one column-two entry is $-1$.
Thus its ordered one-link reading is
$3(1-i)/(832\sqrt{13})$. The singular terms are differentiated
as minors even though the undifferentiated massless two-row
term vanishes on that locus. The high-energy subtraction uses
the unique octet metric in the two row positions, including
the subtraction of the trace in the defining matrices. Each ordered clover row
has the uniform bound above before the logarithmic conversion.
The resulting local differential subtraction and full signed
four-spinor identity are [the same estimates](subtraction.md)
with no neutral or component term.
