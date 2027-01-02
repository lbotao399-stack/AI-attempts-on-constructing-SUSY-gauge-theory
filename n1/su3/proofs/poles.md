# Unsubtracted single and double breaking coefficients

OpenAI Codex, 2027-01-01. E07.1 and E08.1. Compare the
[single pole](../../research/overlap_adjoint_20261205/overlap_edge_pole_dec23.md)
and [two-equation coefficient](../../research/overlap_adjoint_20261205/overlap_repeated_pole_dec23.md).
All fields, weights, masses and tests are as in
[breakings](breakings.md) **before** adding any breaking contacts.
The full equation correction remains.

## 1. Finite displacement moments

Let $U_{xy}$ carry colour from $y$ to $x$ on a fixed translated
finite path. For fixed offset $z=x-y$,
\[
 \mathbb E_m\big[Y_q(x)\cdot R(U_{xy})Y_p(y)\big]/8
  =\int e^{it\cdot z}\,L_{qp}(t)\,d\mu(t)+o(1),                       \tag{1}
\]
where $d\mu=d^4t/(2\pi)^4$ on $[-\pi,\pi]^4$.
For $w_i=2\sin(t_i/2)$ and $c_{ij}=\cos(t_i/2)\cos(t_j/2)$,
$L$ is $c$ on both sides of the orthogonal projection onto
$w\wedge\mathbb C^4$ on two-forms. Define the projection as
zero at the origin. In particular
$L_{pp}=c_p^2(w_\rho^2+w_\sigma^2)/|w|^2$ for $p=\rho\sigma$.

Here are details of the finite-offset extension of tiles (9).
By translation take a mean over that tile, discarding a fixed
width at each box boundary at cost $O_z(1/L)$ in expectation
by the uniform face second moment of tiles §4. The width also
covers the whole path. Bad boxes cost $O(d^2)$ on the common
event by (2) there. All exceptional events there are harmless
at price $C\beta$. In a good box the tree-frame links are
within $C_A g L^3$ of identity by filling the tree chord with
$O(L)$ faces each bounded by $C_A g L^2$ in chord. Thus the
bounded-length path can be erased at cost $o(1)$ after
Cauchy–Schwarz on the averaged squared clovers.

Use the same open comparison as in tiles §§4–5. For clarity,
apply the Gaussian norm concentration to each of the two
columns and their sum, indexed on the common interior with
one column shifted by $z$. These full linear arrays have
operator norm bounded by a constant since shifting and
restricting indices are contractions and the curl projection
has norm one. The root mean square on box $Q$ thus has
Lipschitz constant $C/\sqrt{v_Q}$ and the tile-normalized
square sum norm of deviations from each box's reference
root second moment has Lipschitz constant $C/\sqrt W$
in the notation of tiles. Its mean is $O(1/L^2)$ by the
variance bound and the inequality between the first and
second root moments used there. Restrict the deviation
norm to good boxes and use nonnegativity for the omitted
boxes in the Gaussian comparison. At threshold $d$ its
failure probability $C e^{-cWd^2}$ absorbs the log cost
$C W\ell^2/L$. The deterministic linearization error per
clover is $O_A(1/L)$ in the tree frame. Polarization
therefore replaces the good-box averages by Gaussian
covariances with $o(1)$ error. The bad-box volume loss
on bounded reference covariances tends to zero.

For these covariances apply the deletion estimate in tiles
§5 **after** composing the two clover maps with the indicated
restrictions and shifts. Trace norm costs only bounded
operator factors and the sum of absolute diagonal differences
is at most trace norm. Thus the discrepancy from the periodic
reference is $O_z(W/L)$, including the fixed extra strips.
In midpoint coordinates the clover is centered at a site,
so the shift supplies exactly its Fourier phase. The periodic
projection gives the displayed $L$ and the periodic sum
converges by boundedness and continuity off the origin.
There are eight identical Gaussian colours. This proves (1).

## 2. The one-breaking residue

Order an equation $(i,\alpha)$ at $y$, a breaking of spin
$\gamma$ at $x$ and a curvature $(j,p)$ at $z$. Sum the
physical fields with test $h(W)\Phi(ay,ax,az)$ and denote the
answer by $H_p^{i\alpha,\gamma,j}$. Set
\[
 b_i=1-\cos t_i,\qquad
 D_s=\tfrac12(1+(\sum b_i-1)/\sqrt{1+2\sum_{i<j} b_i b_j}),\qquad
 K_m=\int [m+(1-m)D_s] L_{pp}\,d\mu .
\]
Then
\[
 a C_{\delta\alpha}H_p^{i\alpha,\gamma,j}
 =-2\delta_{ij}(\gamma^p)^\gamma{}_\delta K_m
       \int h\,dH\int\Phi(X,X,X)\,d^4 X+o(1).                       \tag{2}
\]
In fact $0<K_0\le K_m\le\kappa$ since $0\le D_s\le1$ and
$D_s>0$ wherever a sine is nonzero. The error is uniform on
the unit ball of breakings (2). The extra $a$ in this
diagnostic is outside the physical coefficient.

The equation hits the breaking with $-C^{-1}$ at the actual
slot site. In the cubic this leaves a two-row contraction
at each of the three choices with signs $+,-,+$ in the
left derivative. The diagnostic has power $a^4$. Using
the localization of breakings §4, $x$ has polynomially many
choices at fixed $y$. Apply products §2 to the two transports
at $y,z$ with weight $a^2$ each. All exclusions costing
one power suffice. Only $y=z$ remains, the terminal function
has its Haar mean and the local dot is divided by eight.
Restore the approximations. The joint arguments may be
replaced by the common physical position at $o(1)$ cost by
the kernel ranges and one test derivative. In particular
the two shifted current terms in $-\partial^c S$ give
opposite readings after reindexing and this replacement.
The replacement only concerns the residue.

For the force term $x=y$. In the dot with $F_p$ its mean
is zero by simultaneous inversion of all axes about $y$.
The four oriented clover loops permute and $\Pi_0$ commutes
with the permutation. The two force directions exchange with
a minus from link reversal. The spin lift $\Gamma$ intertwines
the signed Wilson shifts with their reflected ones after seam
relocation, preserves $C$ and conjugates the overlap operators.
Seam relocation uses site signs. Site permutations and these
signs have determinant one on the 32-component site blocks,
as does $\Gamma$. Thus the single Pfaffian and gauge law
are preserved. This treats both gauge pieces. In the cubic
the two inverse powers of $g$ cancel the $g^2$ and the
remaining contraction costs $1/m$. At fixed hit site the
sum over the anchor and residual indices of the marked
coefficient is bounded by forces §1, also when the hit lies
within the bilinear, by the same exponential diameter bound.
The remaining clover has first moment $O(g)$, so the cubic
cost is $O(g/m)=o(1)$.

After charge multiplication the last contribution per
diagonal site is
\[
 -\tfrac{2}{8}\sum_{x,q,I,J} \mathbb E_m
   [Y_q^I(x)Y_p^J(y)(\gamma^q D_m(x,y)_{IJ})^\gamma{}_\delta] .
\]
The sum over $x$ here has an exponentially small displacement
tail by the series and the single-site second moments.
At fixed displacement replace $D_m$ by the free kernel times
the fixed return. To justify this first retain a fixed degree
of the sign polynomial. Its finite tree box has each link
within $C_{\rm degree}\sqrt\tau$ of identity when all face
deficits are below $\tau$, by finite square filling. On this
event use the uniform mean absolute clover product. Off it
use $C\beta$ and replacement (1). Send the spacing to zero,
then $\tau$ to zero and then the degree to infinity using
the uniform exponential tail. Formula (1) now gives the
momentum integral. The vector part integrates to zero by
simultaneous inversion. Off-diagonal plane entries either
vanish or carry two different odd sine factors, while $D_s$
is even in each coordinate by the symbol of finite §2.
This leaves the scalar in (2), including its equation-first
minus sign.

## 3. A double pole without changing the gauge measure

Choose $h=1$, a fixed corner colour $i$, a unit spinor $u$,
$v=\gamma^p u$, and $\mathcal J u=J\bar u$ of finite §2.
Use real compact smooth $f,\chi$ with $\chi=1$ near the
support of $f$. Write $E_u$ for the physical equation tested
with $f u^TC$, $B_v$ for the physical breaking tested with
$\chi v^*$, and $F$ for the physical curvature of colour $i$
and plane $p$ tested with $f$. Then
\[
 -a^2\operatorname{Re}
  \langle E_u E_{\mathcal Ju} B_v B_{\mathcal Jv}\rangle
 \ge (4K_m^2/\kappa)\int f^2-o(1).                                 \tag{3}
\]
This includes the lower bare mass sequence.

At fixed links let $[\,]$ be the normalized Berezin moment
and $d_u$ the left odd derivative taking $\lambda_y$ to
$-a^{3/2} f(ay) R_y^T e_i u$. Set $X(v,u)=a[d_u B_v]$.
For $w=\mathcal Ju$, $A=B_v,A'=B_{\mathcal Jv}$ the two
corrected equation hits give minus the moment of
\[
 d_w d_u(AA')=(d_uA)(d_wA')-(d_wA)(d_uA')
              +(d_wd_uA)A'+A(d_wd_uA') .
\]
The overall minus is from the first equation crossing the
second. $J^TCJ=\bar C$, $J\bar J=-1$ and real adjoint
transport give $\mathcal J$ symmetry of every linear kernel.
The covariance satisfies $G=J\bar G J^T$ and each varied
bilinear satisfies $J^TC(\mathcal X D_m)J=\overline{C(\mathcal X D_m)}$.
The same identities hold at every site and with the real
profiles. Thus $X(\mathcal Jv,\mathcal Ju)=\overline{X(v,u)}$
and $X(\mathcal Jv,u)=-\overline{X(v,\mathcal Ju)}$.
The contractions internal to the first two products,
including $a^2$, give exactly
$|X(v,u)|^2+|X(v,\mathcal Ju)|^2$ before gauge expectation.

For the other terms strip the site powers from hits and
insertions. Together with the diagnostic the remaining
power is $a^4$. The cubic coefficient of $B/g$ is bounded
by $Cg\exp[-c(|y-x|+|z-x|)]$ for its two off-anchor
indices by forces §1. The once-hit matrix has absolute
sum $C g a^{-4}$ and maximum row and column sums $Cg$,
hence Hilbert–Schmidt norm $\le Cg a^{-2}$. The twice-hit
vector similarly has norm $\le Cg a^{-2}$ and the unhit
internally contracted vector costs $Cg a^{-2}/m$.
The unhit linear vector has root mean squared norm at most
$C a^{-2}$ by $\|D_m\|\le1$, the clover second moment and
the force bound. For the latter, the Wilson term in $E/g$
is bounded per face by $C\sqrt{s(U_p)}/g$ since
$\operatorname{tr}T_a=0$, and the convolution term costs
$O(g)$ in $L^2$ by replacement §5.

A crossing between the two once-hit matrices requires two
crossed propagators. The trace inequality with the two
Hilbert–Schmidt norms and two covariance operator norms
bounds its cost by $C g^2/m^2$. The twice-hit terms cost
at most $C(g/m)(1+g/m)$ by the vector bounds and one
covariance operator norm. Both errors vanish. Finally
(2) gives $\mathbb E_m[X(v,u) F]=-2K_m\int f^2+o(1)$
while products §4 gives $\mathbb E_m F^2=\kappa\int f^2+o(1)$.
Cauchy–Schwarz in the original gauge probability proves (3).
