# Three separated sites and a nonvanishing transfer multiplier

OpenAI Codex, 2027-01-01. E15.2. Use [rim](rim.md),
[ring](ring.md), [nonzero](nonzero.md) and [phase](phase.md).
We give the changes to the
[two-site descent](../../research/mass_gap_20261227/gap_separated_descent_dec27.md)
for the common threshold argument. Use the internal
rows before the two factors of $\sqrt2$ of plateau.

## 1. Identities before taking a finite part

In the spin frame of rim §1 let
$h=3/(2\bar r\,\dot\epsilon_{-+})$. Put $a=-h q'R$.
By tensor (2),(5) and the antisymmetric projection
of $\bar J$,
\[
 a_{i-}=Q_i\varphi-h q R_{i+},\qquad
 qa_\mu=\partial_\mu\varphi,\quad q\varphi=0 .
\]
Indeed $q'R_{i-}-qR_{i+}=(2/3)\bar r\,\dot\epsilon_{+-}
\Lambda_i$. With $b_{1+,2+}=B_*$ of rim §4 and
$b_{i-,\mu}=Q_i a_\mu+h\partial_\mu R_{i+}$
(antisymmetrize with factor $1/2$ on two minus slots),
\[
             \partial_\nu a_\mu-\partial_\mu a_\nu=q b_{\nu\mu}.
\]
These are identities including scalar parts by vacuum
annihilation, invariance and the single-field actions
of locality (3).

Use $c_i=-1,0,1$, $x_i=X+c_i r w$, $w$ a unit vector.
For a set $I$ put $\Phi^I=\prod_{j\notin I}\varphi(x_j)$.
Write $\Phi=\Phi^\emptyset$. For displacements $u_i$
write $a_{i,u_i}=u_i^\nu a_\nu(x_i)$, likewise for $b$.
Use center derivatives and define
\[
 \begin{split}
 U_\mu&=\sum_i a_{i,\mu}\Phi^i,\qquad
 V=\sum_i a_{i,u_i}\Phi^i,\\
 Z'_\mu&=\sum_i b_{i,u_i\mu}\Phi^i
           +\sum_{i\ne j}a_{i,u_i}a_{j,\mu}\Phi^{ij},\\
 qU_\mu&=\partial_\mu\Phi,\qquad
 \delta U_\mu=\partial_\mu V+qZ'_\mu .                              \tag{1}
 \end{split}
\]
The second odd factor contributes with minus sign
under $q$, canceling the derivatives of $\Phi^i$ in
$\partial_\mu V$. The first gives precisely the
variations at sites other than the $a$ site. In
particular there is no $1/2$ on the ordered pairs.

In any good component $y$ of phase §§2–4 the triple
has constant expectation for arbitrary distinct points
by the same single variations and vacuum annihilation.
Put the points on the Euclidean time axis with two
positive gaps. Increasing both gaps to infinity gives
$v^3$ for $v=\omega_y(\varphi)$ by heat convergence
to the invariant line, leaving fixed heat margins at
the fields. On the other hand finiteparts (5) applied
at a spatial direction at order nine gives this value
up to $O(r^{1/2})$ from the local expansion. The latter
has expectation independent of the direction even
for Euclidean rotations by phase §4. Hence we may
use the averaged coefficient of ring §5 and take
$r\downarrow0$. Its $qY_r$ has expectation zero at
every $r$. Therefore
\[
          v^3=\xi,\qquad |v|=|\xi|^{1/3}>0 .                       \tag{2}
\]
The central number $\xi$ is that of nonzero §4.
This argument does not require selecting a real cube root.

## 2. Finite parts in the common space

For each product use finiteparts §§3–4 through the
sum of field weights, retaining the number. Keep
displacement factors outside the expansion. Thus for
angular or logarithmic radial motion they contribute
an extra $r$ in $V,Z'$. Use a single real linear
extension of limit on the finite span of the radial
coefficient functions, their integrals from a
variable positive lower endpoint to one against
$dr/r$, the coefficients of $Y_r$ and conjugates.
Extend a basis of convergent combinations. Take the
ordinary limit of every convergent error. This is
well defined also for identities of fields on separated
tests by the fixed finite detection on the original
quotient, with one additional test for the number.
All angular dependence is in finite-dimensional
rotation matrices by finiteparts §4. The spatial
remainder in (5) there is uniform in direction, also
after any fixed center derivatives and variations
with enlarged energy powers.

Write superscript $0$ for this finite part at fixed
direction, subscript $0$ for its angular mean, $Y$
for the finite part of $Y_r$. By (1) and ring §5
\[
       \Phi_0=\xi\,1+qY,\qquad q(U_{0,\mu}-\partial_\mu Y)=0 .
\]
For $\mu=i+$ the difference has left spin $1/2$
and right weight one. Thus it equals $q$ of a
field of left spin $1/2$ and right weight $3/2$
by rim §5. Use a left-equivariant inverse in this
block. Split $Y=Y_{1/2}+Y_>$ by dotted spin. Its
left spin is zero and right weight $1/2$, so
$Y_{1/2}$ is linear in the plus spinor $z$, with
$Y_>$ a finite sum at spins $\ge3/2$. These
choices are made at a fixed frame and transported
by rotations.

Take $u_i=c_i r\,dw$ in (1). Move angular derivatives
onto smooth tests before taking finite parts.
With $\mathcal L=\Delta_{S^3}^{-1}\operatorname{div}$
on the mean-zero part we obtain
\[
 U^0_\mu(w)-U_{0,\mu}=\partial_\mu\mathcal L V^0+
                                           q\mathcal L Z'^0_\mu .
\]
For spatial $w$ integrate (1) with $u_i=c_i r w$
against $dr/r$ up to one and take the same finite
part at the lower endpoint. For a real future null
direction $n=u z$ with $n^0=1$, $n\cdot w=0$, this gives
\[
            U_n(1)=\partial_n K_w(z)+qZ_{w,n}+\partial_n Y_>.       \tag{3}
\]
Here $K_w$ is $Y_{1/2}$ plus the two angular and
radial primitives from $V$. It is linear in $z$
since $q'R$ is. The even $Z_{w,n}$ includes the
primitive of the mean difference and the two
primitives from $Z'_n$. In the boost convention of
[the curl estimate §2](../../research/mass_gap_20261227/gap_curl_locality_dec27.md)
it has weight two. Indeed the mean primitive has
indices of weight $1/2+3/2$, the $b_{wn}$ components
are $B_*$ and the extreme mixed formula above, and
$a_w,a_n$ have weights $1/2,3/2$. Scalars contribute
zero. For $\mathcal L$ use equivariance of the angular
coefficient tensors with frame transformed too. The
stabilizer of $w$ intertwines the finite-dimensional
maps and hence so does its complexified Lie algebra,
including the boost in question. This calculation
uses no boost of a Euclidean integration path.

For precision, the locality and graph estimates of
the two-site descent §3 apply with at most three
factors. At a fixed positive minimum spacing $\delta$
time transfers of maximum size $K>C(1+L)$ between
external bands below $L$ include a lowering by
$\ge K/8$ up to fixed shell conventions. Partition
the rescaled boxes sufficiently finely to retain
this lowering. Commute that factor to the right
by truncating both time kernels at $\delta/4$.
The errors cost $C_{\delta,m}K^{-m}$ for any $m$
after polynomial losses, and the full lowering at
the right kills the band. The other shells cost a
polynomial in $1+L$ by energy (5). Common time
smearing gains arbitrary powers of the difference
of the external energies by a smooth transfer
cutoff on unit blocks. Thus compact mollification
at the sites converges after that smearing in each
output graph norm with sufficiently high input
order, first on bounded bands and then by the
tail bound. For the radial integral cut first at
$\delta$, integrate the local coefficients explicitly,
and use $2C\sqrt\delta$ for the omitted remainder by
finiteparts (5). Apply the same smearing estimate.
This proves locality on the closed segment with
arbitrary slight enlargement and the graph bounds
for (3), its adjoint and its variations, uniformly
in the good components by phase (2).

## 3. Transfer at the large end

For $r\ge1$ use the radial displacement. Define
\[
 W_r=U_n-v^2\sum_i a_{i,n},\quad
 N_r=V-v^2\sum_i a_{i,u_i},\quad
 M_r=Z'_n-v^2\sum_i b_{i,u_i n}.
\]
Only the first sum in $Z'_n$ is modified. The
single-site identity gives $dW_r/d\log r=
\partial_n N_r+qM_r$. Subtract $W_1$ in (3) at
transfer $k$ and integrate to $R\ge1$. Then
\[
 \begin{split}
 v^2(1+2\cos(k\cdot w))a_n={}&
 \partial_n\left(K_w+\int_1^R N_r\,dr/r\right)
 +q\left(Z_{w,n}+\int_1^R M_r\,dr/r\right)\\
 &+\partial_nY_>-W_R .                                             \tag{4}
 \end{split}
\]
In particular the coefficient at zero is the
derivative of the cubic at $v$.

For the low bands $P_E$, $0<E\le1$, the power
bounds of the curl estimate (7) give $E^2$ on
$R_\mu$ by spin one and its zero mean, hence
$E^{5/2}$ on $a_\mu$ by the charge. They give
$E^3$ on $B_*$ by spin two, and the mixed $b$
formula has this power by a charge or derivative.
For $\sigma=\varphi-v$ divide $qa_n=\partial_n
\varphi$ on each transfer shell of radius $t$
using finitely many null axes with $|k_n|\ge ct$.
The odd extreme component bound there costs
$C E^{5/2}(t/E)^{3/2}$. Thus after the charge
and division one sums $CE^2(t/E)^{1/2}$. The
constant transfer term vanishes by centering as
in the curl estimate §1. These estimates are uniform
since their inputs are the graph bounds of phase,
locality and the charge bound.

Each field of power $d$ multiplied by $r^d$ has
uniform polynomial band bounds with Hamiltonian
$rH$, by the low estimate below scaled energy $r$
and absorption in the high power above. Apply §2
at spacing one. In $M_r$ the terms have powers
$3+2-1$ or $5/2+5/2-1$, with two extra powers
when there is a further $\sigma$. In $W_r$ they
have at least $5/2+2$. Thus $r^4 M_r,r^{9/2}W_r$
and their scaled variations have uniform polynomial
bounds. Their boost weights are two and $3/2$.
The $N_r$ are linear in $z$.

## 4. Discarding the gradient

On small shells the reciprocal in (4) has bounded
smooth multiplier cost in the divided variable
uniformly by (2). It is independent of the spinors
on a fixed circle $u^t w z=0$. At a fixed divided
transfer nonzero matrix $k$, let $A(z)$ be the
two quadratic components of the descendant, and
allow one unknown linear gradient $Y_w(z)$ per
circle. Four distinct projective samples on a circle
suffice to test $u^t(A-kzY_w)=0$ there. Substituting
the alternating rotation of $wz$ for $u$ gives a
binary cubic. Since $w$ is invertible, vanishing
means $A=kzY_w+wzL_w$ for linear $L_w$. Hence
$\det(kz,A)$ is divisible by $\det(kz,wz)$.
On the complexified spatial hyperplane the map to
these latter quadratics has rank at least two.
For invertible $k$ its kernel is contained in the
line of $k$. For rank one $w$ must map to the
image line of $k$, a two-dimensional space of
matrices cut further by the nonzero time trace.
Thus one can use four real spatial directions with
nonzero pairwise nonproportional quadratics. A
nonzero cubic cannot have four such quadratic
divisors. Hence $L_w=0$ for each and the kernel
is exactly the two common gradient parameters,
including at null transfer. Invert a maximal minor
locally and use a finite smooth partition on the
divided sphere as in the two-site descent §5.
The curl kills this kernel and restoring the
radius costs one power of it. This gives precisely
the recovery estimate needed from (4).
