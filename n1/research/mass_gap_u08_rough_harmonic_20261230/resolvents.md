# Small relative perturbations and the low block

Use [the chart](chart.md) throughout, including the counting convention
and the circle of §2. The subscript 0 means $t=0$ at the given angle.
Write $\|\cdot\|_{S_4}$ for the Schatten norm, $\|\cdot\|$ for the
operator norm and $\|\cdot\|_q$ for the site norm with Euclidean
spin-colour length. Thus $\|G\|_{S_4}^4=\operatorname{Tr}((GG^*)^2)$.

## 1. Counting Sobolev bound

For any unitary links, including AP seam signs, let $\nabla_\mu$
be the corresponding forward difference, without division by $a$.
For $v(x)=|u(x)|$,

$$
 \|u\|_4\le n^{-1}\|u\|_2+3\max_\mu\|\nabla_\mu u\|_2 . \tag{5}
$$

Here are details, also formalized in
[Line](RoughHarmonic/Line.lean),
[Budget](RoughHarmonic/Budget.lean),
[Loomis](RoughHarmonic/Loomis.lean),
[Torus](RoughHarmonic/Torus.lean),
[Axes](RoughHarmonic/Axes.lean) and
[Sobolev](RoughHarmonic/Sobolev.lean).
On each line parallel to direction $\mu$, bound $v^3$ by the line
average of $v^3$ plus its total variation, denoted together by $b_\mu$.
This follows by telescoping from each possible starting site and
averaging. Sum $b_\mu$ over transverse sites. Using
$|x^3-y^3|\le\tfrac32(x^2+y^2)|x-y|$, the reverse triangle inequality
for each transported pair, and Cauchy–Schwarz on the whole grid, gives

$$
 \sum b_\mu \le \|v\|_4^2
   \left(n^{-1}\|v\|_2+3\|\nabla_\mu u\|_2\right).
$$

Pointwise $(v^4)^3\le\prod b_\mu$. When one coordinate is summed
out, one factor on the right is independent of it. Apply three-factor
Hölder on that coordinate to sum each of the other three factors
separately. Iterate on the four coordinates to get
$(\sum v^4)^3\le\prod_\mu\sum b_\mu$. Cancel $\|v\|_4^8$ when
nonzero. This proves (5), including the mean term on the torus.

## 2. Free inverses and site weights

Use any one of the following free matrices $G$ on the full space.

* $(D_0-z)^{-1}$ with $|z|=c_*a$.
* $(Q A_0 Q|_{Q})^{-1}$ extended by zero on $F$.

Here and below restriction to a projection means restriction to its
range. On every colour and effective momentum their multiplier norms
are $\le C/(a+|p|)$. For the first matrix use normality and the gap
on the circle, with $|p|=O(a)$ on the selected low modes. For the
second use $|m+(1-m)\lambda|^2=m^2+(1-m^2)|\lambda|^2$ on the
GW circle and the omission of the entire low block. Consequently

$$
 \|G\|\le C/a,\qquad \|G\|_{S_4}^4\le C a^{-4} L,\qquad
 L=1+\log n. \tag{6}
$$

Indeed shells $j a\le |p|<(j+1)a$ contain at most $C_d(j+1)^3$
points, by placing disjoint mesh cells about them. Distances are
periodic, so only boundedly many lifted copies are needed.

Let $M_0$ be any uniformly bounded AP Fourier multiplier diagonal in
Cartan weight, including a free Wilson resolvent on the fixed sign
contours or a product with a signed shift. The flat covariant gradient
has multiplier $e^{ip_\mu}-1$. Plancherel and (6) give
$\|\nabla_\mu M_0G\|\le C$ and $n^{-1}\|M_0G\|\le C_d$.
By (5), $\|M_0G\|_{2\to4}\le C$. Therefore a site multiplication
$B'$ with pointwise norm bounded by $b_x$ and $\sum b_x^4\le C\eta^4$
satisfies

$$
 \|B'M_0G\|\le C\eta,\qquad
 \|B'M_0G\|_{S_4}\le C\eta L^{1/4}. \tag{7}
$$

The first estimate is Hölder, as in
[critical_multiplier](RoughHarmonic/Multiplier.lean).
For the second, factor $B'$ as a block contraction times the scalar
diagonal $b$, taking zero on zero blocks. Write $Y=M_0G$, $X=YY^*$.
Then

$$
 \|bY\|_{S_4}^4=
 \sum_{x,y} b_x^2 b_y^2\|X_{xy}\|_{\rm HS}^2
 \le \sum_x b_x^4 \sum_y\|X_{xy}\|_{\rm HS}^2
 =\frac{\sum b_x^4}{V}\|Y\|_{S_4}^4.
$$

Use $2b_x^2b_y^2\le b_x^4+b_y^4$ and $X^*=X$.
The row mass is independent of $x$ by the AP translation law.
Equivalently the diagonal site blocks of $X^2$ are identical
Fourier averages, since every plane wave has squared modulus $1/V$.
This is the counting factor in [site_fourth](RoughHarmonic/Site.lean).
Now use (6) and $Va^4=d^4$. In (7) a shift to the left of the
weight can instead be put into a bounded left factor.

## 3. Uniform inverses and three derivatives on the low circle

Fix Wilson contours in the common gap around the two real bands.
Write $R_H$ and $R_{H,0}$ for the corresponding resolvents,
$\Delta H=H_W-H_{W,0}$ and $E=D-D_0$. Below the sign of the
resolvent identity depends on using $H-z$ or $z-H$ and is immaterial
to the estimates. Each term of $\Delta H$ is a signed nearest-neighbour
hop with a site coefficient bounded by $C\|B_\mu(x)\|$, possibly
shifted by one site. The adjoint lift and its inverse satisfy this
bound by the exponential formula. Equations (6)–(7) apply to
$\Delta H R_{H,0}G$, also with extra fixed free spin multipliers.
The exact sign difference is a sum of fixed length contour integrals
of $\Gamma R_H \Delta H R_{H,0}/2$ with the appropriate scalar factors.
Both Wilson resolvents have bounded norm. Hence

$$
 \|E G\|\le C\eta,\qquad \|E G\|_{S_4}\le C\eta L^{1/4}. \tag{8}
$$

This step uses the *relative* estimate. The absolute bound
$\|E\|\le C\eta$ alone is too large to compare the low spectra.

By taking $\eta_0$ small, all the following right factors have norm
at most two. On the low circle use
$R=(D-z)^{-1}=G(1+EG)^{-1}$. For the high compression let
$K_Q=QAQ|_Q$ and write its inverse extended by zero as
$R_Q=G(1+(1-m)QEG)^{-1}$ with the second choice of $G$.
The last factor acts as the identity on $F$. In particular both
inverse bounds in (6) still hold up to constants, even when $K_Q$
is nonnormal. Moreover $\|R-G\|\le C\eta/a$ on the circle.

The $j$th angular derivatives of either $D$ cost $C_j a^j$ for
$j=1,2,3$. Those of $E$ cost $C_j a^j\eta$. This follows by
differentiating the fixed Wilson contours and hops. In a difference
of products, one changed hop or changed resolvent costs the extra
$\eta$, also after differentiating a hop. For the low resolvent
each additional inverse costs $O(a^{-1})$ but has a derivative
of positive order next to it. Subtract the free expression, replacing
one factor at a time. It follows that $\|R-G\|_{C^3}\le C\eta/a$.
Integration on the circle, with an extra $z$ for the second estimate,
gives

$$
 \|P-F\|_{C^3}\le C\eta,\qquad
 \|DP-D_0F\|_{C^3}\le C a\eta. \tag{9}
$$

There is no moving-boundary term because the circle was fixed.
Normality makes $P$ orthogonal, and (9) gives rank eight.
All other heights are at least $c_*a$.

## 4. Transfer to the varying quaternionic pencil

We spell out where the larger residual class enters the
[earlier transfer, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/mass_gap_u08_harmonic_pencil_20261230/physical.md).
Both $P,F$ respect chirality and quaternionic reality since the
spectral disk is invariant under conjugation. Put
$W=PF+(1-P)(1-F)$. Then $W^*W=1-(P-F)^2$,
$PW=WF$ and $W-1=(P-F)(2F-1)$. For
$U=W(1-(P-F)^2)^{-1/2}$ the binomial series and (9) give
$\|U-1\|_{C^3}\le C\eta$. This unitary preserves both symmetries.
Since $\|D_0F\|_{C^3}\le Ca$, we have
$\|U^*DPU-D_0F\|_{C^3}\le Ca\eta$.
The compressed Cayley transform $X\mapsto X(1-X)^{-1}$ is smooth
in a common ball of norm less than one containing both compressed
operators. It is used only on the low block. On that block the GW
identity makes this transform skew-adjoint and grading-Hermiticity
makes it off-diagonal.

Divide by $a$. In the [quaternionic frame](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/post100_actual_physical_source100_20261230/U08-U09-actual-quaternionic-two-by-two-affine-harmonic-pencil-uniform-quadratic-sublevel-dec30.md)
the free linear Weyl term is $q I_2$ with $q$ a fixed invertible
real-linear coordinate on the four angles. In fact on the selected
charged modes $p=\pm2a\theta$, and the linear part of the half
overlap is $i\gamma\cdot p/2$. The free remainder after division by
$a$ is $O(a)$ through three derivatives by Taylor expansion.
Thus the transported normalized Weyl block is $qI_2+E_1(q)$ with
$\|E_1\|_{C^3}\le C_0(\eta+a)=\alpha$. A fixed rescaling of the
ball and its output only changes $C_0$ and the volume constants.

The [varying pencil theorem, part 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/mass_gap_u08_harmonic_pencil_20261230/proof.md)
therefore applies, with $\eta_0$ and $a$ chosen small enough. For the
two quaternionic singular values $s_1\le s_2$, in angular coordinates,

$$
 |\{s_1\le v\}\cap J|\le C v^2(\alpha+v)^2,\qquad
 |\{s_1s_2\le v\}\cap J|\le C v^2. \tag{10}
$$

This use of the earlier result depends on the low-block estimate (9)
and the fixed Jacobian. No smooth density hypothesis from the previous
application is used.
