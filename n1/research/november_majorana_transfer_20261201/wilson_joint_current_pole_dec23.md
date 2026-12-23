# A nonzero inverse-spacing Wilson contact in the full thermal integral

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
E07, E08 and E10 at D02 and E12. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December UTC.
Use the [common regulator (1)](wilson_joint_current_target_dec23.md).

## 1. Ordered spin and color tensor

Let $p=\rho\sigma$ with $\rho<\sigma$ be a positive plane.
Write $R_y$ for the adjoint transport from site $y$ to its cell
corner. In the lift we take the spin signs off the support.
Use the following ordered product summed over the three sites
against $\Phi(ay,ax,az)$:
$$
 a^{3/2}(R_yD_W(m)\lambda(y))^{i\alpha},\qquad
 a^{-1/2}B^\gamma(x)/g,\qquad
 a^2(R_z F_p(z))^j/g .                                               \tag{1}
$$
In (1) $D_W(m)$ acts on the full gluino before evaluation.
Here $i,j$ are orthonormal color components and
$\alpha,\gamma$ spin components. Write $H^{i\alpha,\gamma,j}_p$
for the resulting density. The charge form is $C$, the
inverse color metric has entries $\delta^{ij}$ and $K_1(p,p)$
is the measured vertical pair coefficient of
[cells (1)](wilson_magnetic_cells_dec23.md).
With the original ordering, no additional subtraction, and
$M=26$, we obtain
$$
\boxed{\begin{aligned}
 &\mathcal A_s\left(
 a C_{\delta\alpha}H^{i\alpha,\gamma,j}_p
 -\delta^{ij}(\gamma^{\rho\sigma})^\gamma{}_\delta
 \left(\frac14+m K_1(p,p)\right)
 \int_{\mathbb R^4}\Phi(X,X,X)\,d^4X
 \right)
 \le o(1)\|\Phi\|_{C^M}.
\end{aligned}}                                                       \tag{2}
$$
The labels of the fixed plane are not contracted in (2).
The same formula holds with $H_p/H_\emptyset$. The error
is uniform over the masses and thermal geometries in the target.
In particular the coefficient depends on the bare mass at
the actual cutoff. No limit of the mass is needed in (2).

The inverse-spacing term cannot be set to zero anywhere in
the mass cap. Indeed $0<K_1(p,p)<2/3$, so
$$
              \frac14+mK_1(p,p)>
                         \frac14-\frac{1}{3888}=\frac{971}{3888}.
                                                                    \tag{3}
$$
For any one equal color, no sum, apply
$-\operatorname{tr}_{\rm spin}(\gamma^{\rho\sigma}\,\cdot\,)/4$
to (2) and choose diagonal test integral one. The projected
limit after multiplying by $a$ is bounded below by (3) in
the lower limit. This uses $(\gamma^{\rho\sigma})^2=-1$.
The factor $a$ diagnoses the divergence of (1). It is not
a change of the physical source weights.

## 2. One equation leaves two transported colors

Use [Ward (10), (18)–(20)](../stage30_20261124/wilson/ward/current_and_ward.md)
to write $B$ as the linear part
$$
 -\gamma^\nu E_\nu\cdot\lambda
        +\gamma(F)\cdot(D_W(m)\lambda)
        -\partial^{c\mu} S_\mu
                                                                    \tag{4}
$$
plus the entire cubic of (19) there. The dots denote
the adjoint metric, Lorentz slots use the Euclidean metric,
and $\partial^c$ is the dimensionless central difference.
For example the middle term uses $\gamma^{\mu\nu}F_{\mu\nu}/2$
with both orientations. Apply the equation identity (13) there
with the equation first. Its partner is one slot at $y$, at
the anchor $x$ or a nearest neighbor. In the linear part
$C_{\delta\alpha}(C^{-1})^{\alpha\eta}=\delta_\delta{}^\eta$
selects the spin column of the **full coefficient of the
partner**. In particular for the middle term of (4) the
ordered mixed block before this contraction is
$C^{-1}D_W^T$ with its color rotations, not $C^{-1}$
alone. With $\lambda^{k\eta}(y)$ in the original frame
and the adjoint metric used to pair the clover with
$D_W\lambda$, its spin contraction is
$$
 C_{\delta\alpha}(C^{-1})^{\alpha\eta}
      \big(\gamma(F_j(x))\big)^\gamma{}_\tau
      D_W(m;x,y)^{j\tau}{}_{k\eta}
   = \big(\gamma(F_j(x))\big)^\gamma{}_\tau
      D_W(m;x,y)^{j\tau}{}_{k\delta}.
$$
Here $j,k$ are internal colors in this identity only,
with $F_j$ the metric component of the clover. The free
$k$ slot pairs with the transported equation color via
the inverse color metric. This retains both neighbor
hops, treated in §§3–4. In the cubic retain
the three left-derivative signs $+,-,+$ and both remaining
rows as an undivided ordered minor. Each resulting factor
at $y$ is a single adjoint, with a bounded number of local
links or rows. The other adjoint is the clover at $z$.
This operation holds through Pfaffian zeros. Including the
$a$ on the left of (2) gives the joint site weight $a^4$
apart from the two factors $1/g$ and the coefficients of $B$.

Set $A=\lceil\beta^5\rceil$. Here are the details of the
reduction to an actual two-column reading.

* Use the arm projections of [current limit §2](wilson_equation_current_limit_dec23.md),
  blob **4adab53da42925ae99ab75b0c9407d87dec06c30**. With the
  local factors and both possible remaining gluinos this
  is the argument of [minor §2](wilson_equation_current_minor_dec23.md),
  blob **eb8f5f8146ef7320715a8a1f920e651f813d88da**. At fixed
  order all long nontrivial arms and high terminal modes
  cost less than any power of $1/N$ after the sums. A surviving
  short component has diameter at most $C A$ and requires at
  least two occurrences. A nonconstant terminal list also
  requires a component touching a root. In that case both
  positions have polynomially many choices in $A$ in the
  fixed support, giving $C a^4\beta^D$ for some fixed $C,D$
  after the weights. This bounds the whole nonconstant
  Fourier contribution. The two occurrences cannot survive
  as two free singletons.
* For the constant coefficient retain only pairs in the
  same cell at tree distance at most $C A$. Near a root use
  the preceding count. Discard $y$ within $C' A$ of any
  cell face with $C'$ sufficiently large. There are at most
  $C b^3 A$ such sites and polynomially many partners per
  site, so this costs $C b^{-1}\beta^D$. Inside the cell,
  two different spatial sites would have to join on the
  initial time face. Thus $z=y+t\hat 0$ on the same vertical
  line with $|t|\le C A$. One may use any sufficiently large
  fixed multiple of $A$ for this last symmetric range:
  an unpaired excess vertical interval contains a long
  nontrivial adjoint and has exponentially small reading.
* The common prefix cancels exactly in the scalar color
  contraction. Indeed gauge invariance projects the two
  external colors onto $\delta^{ij}$ times their dot
  divided by three. The relative path is the straight
  temporal segment, including the empty segment at $t=0$.
  Replace the test by $\Phi(ay,ay,ay)$ at cost
  $C a\beta^D\|\Phi\|_{C^M}$ using just the fixed-position
  bound and the polynomial lag count. Now restore every
  $y$ by defining the same relative vertical reading there,
  with the same face error. This uses translation invariance
  in a lifted ball and no restoration of a different tree
  across the actual cell boundaries. The diagonal quadrature
  is the integral in (2) up to the ordinary $O(a)$ error.
  This last error also absorbs any polynomial in $\beta$.

The resulting lag sums are under the original signed
measure. In particular they use no independence between
the two inserted columns and the physical gauge field.

## 3. The terms that drop out of the leading coefficient

The two endpoints of the divergence in (4) cancel. Indeed
the equation selects the gluino site, hence the clover of
that current is precisely at $y$ for either endpoint. The
only difference was the test at the two neighboring anchors.
For the force term the equation has set $x=y$ and
consumed the only gluino. Up to the fixed spin matrix,
sign and the two normalizations, the gauge reading is the
dot of $E_\nu(y)$ with the vertically transported
$F_p(y+t\hat 0)$ divided by three. The spin matrix
is a spectator. Use simultaneous inversion of all four
coordinates about $y$ after the test replacement. The
vacuum is invariant under inversion. The link in each
reflected positive direction becomes the inverse link,
and the product of the four Euclidean gamma matrices
conjugates every gamma matrix to its negative, preserves
$C$ and has determinant one. Thus the Wilson action, spin
structure and oriented measure are unchanged. In a
representation with a displaced seam one also uses the
spin-frame signs, of determinant one on each site's twelve
components. The closed clover based at the reflected site
is even since both directions invert. The two terms of
the force (7) there interchange with a minus sign by
differentiating the inverse link. In particular the
transport of the incoming derivative is essential.
The vertical transport becomes that for $-t$. Hence the
force contribution sums to zero on the symmetric range,
including the term at zero. The antisymmetric hop of
$D_W(m)$ also cancels: $x=y-\hat\mu$ and $x=y+\hat\mu$
give opposite $\gamma_\mu$ coefficients and reflected
transported clovers after $t\mapsto-t$. These cancellations
require only the gauge marginal since the linear partner
has already been consumed by the equation.

For the cubic use $h=1/\beta$, $g=2\sqrt h$. After taking
one partner, its coefficient in $B/g$ is $g/4$ times a
bounded sum of transported original two-row polynomials.
At $y$ these are fixed-width, even adjoint columns $A$
in [magnetic errors (1)](wilson_magnetic_errors_dec23.md),
blob **fe6d4962cfb752c4a1deb5da713be789e86cd8d2**.
Their color covariance follows by differentiating the
original singlet in that slot. They contain no scaled
faces. On the other end use $M=F_p/g$ with its one free
adjoint. For a column the restricted squared norm
$\|\cdot\|_{-1}^2$ of that proof weights the spectral
ratio $r$ by $(1-r)^{-1}$ up to $r=1-\kappa h$,
with fixed sufficiently small $\kappa>0$. We have
$$
 \sqrt h\,\|A\|_{-1}=o(1),\qquad \|M\|_{-1}\le C .
$$
For the second estimate use [mixed (1), (4)](wilson_magnetic_mixed_dec23.md),
blob **d7ea0533318c74741841ee5eef0cf673f04c7853**,
including [electric time §2](wilson_electric_time_dec22.md)
for the two-transition electric clovers and the transverse
extension there for the third magnetic plane.
For each orientation of the disjoint padded intervals,
summing the absolute values of the integrated lag entries
costs at most
$C\sqrt h\,\|A\|_{-1}\|M\|_{-1}+o(1)$ by the geometric
series and weighted Cauchy–Schwarz in errors §3. Above
the restricted range the errors are smaller than any
inverse power by the single-adjoint gap cited there.
Overlapping intervals have bounded joint readings by
[cylinder patches §§1–2](wilson_electric_patches_dec23.md)
and retain $\sqrt h$.

For clarity these local column estimates use the same
$N=36(3^{3j})^2$ as the earlier single-column sequence,
with lag range $C A<3^{3j}$ eventually. No physical
cell length is changed in (1). Only a fixed patch and a
vertical segment of this shorter range are used after
§2. This proves that the **full** differentiated cubic
gives $o(1)$ in (2). It need not tend to zero in (1)
before multiplication by $a$.

## 4. The scalar Wilson increment

The remaining terms in (4) are the clover at $x=y$
with coefficient $m+4$ and at each of $x=y\pm\hat\mu$
with coefficient $-1/2$ and its one-step path to $y$.
Each plane $q$ of that clover contributes with its
original $\gamma^{\mu\nu}$ for $q=\mu\nu$, $\mu<\nu$.
By mixed (4) the errors for these bounded endpoint paths
are summable in the lag with sum $o(1)$. The free lags
are absolutely summable, so the growing symmetric cutoff
gives the entire sum. The temporal neighbors then contribute
$-1$ times the unshifted sum. In the spatial Fourier
integral of mixed (5) the net multiplier is
$$
        m+3-\sum_{\substack{i=1,2,3\\\text{spatial axes}}}\cos k_i
                =m+u/2,\qquad
 u=\sum_{\substack{i=1,2,3\\\text{spatial axes}}}4\sin^2(k_i/2).
$$
The plane matrix is diagonal after integration. Mixed
electric and magnetic entries vanish at zero temporal
frequency. Each different pair of like type is odd in
some spatial axis and the multiplier is even in each.
The mass contributes $mK_1(p,p)$. For the other term
use normalized integration over $[-\pi,\pi]^3$:
$$
\begin{aligned}
 p=0i:\quad&
 \frac12\int \sin^2 k_i\,\frac{d^3 k}{(2\pi)^3}
                       =\frac14,\\
 p=ij',\ i\ne j':\quad&
 \frac12\int\left[
   \sin^2 k_i \cos^2(k_{j'}/2)
   +\cos^2(k_i/2)\sin^2 k_{j'}\right]\frac{d^3 k}{(2\pi)^3}
               =\frac12\left(\frac14+\frac14\right)=\frac14 .
\end{aligned}
$$
This uses the actual four-leaf filters on **both** ends.
Restoring the equation spin column and the external color
metric gives (2). The vacuum ratio follows since
$H_\emptyset-1$ is smaller than every inverse power
in the same Fourier algebra by [density §3](wilson_magnetic_density_dec23.md).

This is a three-insertion contact. A test separated from
the full diagonal has zero leading coefficient in (2).
The calculation does not infer that subtracting only
this leading constant leaves a bounded remainder.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
