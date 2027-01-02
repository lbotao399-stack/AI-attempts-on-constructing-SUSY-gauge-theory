> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# Fixing the physical chiral line by a single microscopic insertion

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the increasing history on the
selected four-AP sequence A. The calibrated mass below is in
that history's reference units. We relate it to the fixed
history as well. The relation is an equality of physical
fields on the matched sequence. We have no reason to equate
two separately chosen field units.

## 1. Exactly which insertion

Use the two mass coordinates $v_+,v_-$ of
[Witness (1)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md)
with the signs of the corresponding Majorana bilinears.
Let $T$ be the depth of the increasing history, with
$M_{0,T}=a_0/a_T$ and $a_T$ the actual bare spacing.
For the single mass matrix from $s+1$ to $s$ write
$\mathcal M_s$ and put $L=L_{s+1}$, $B_s=L^3\mathcal M_s$.
Use the class of the two scalar masses as an ordered column.
By [Filtered charge §1](filtered-charge.md) and
[Current descent §1](current-descent.md) this is an
invariant block and the linear reflection exchanges the
two basis elements. The antilinear field reflection
also exchanges them. Thus
\[
       B_s=a_s^{\rm m}1+b_s^{\rm m}\sigma_1,\qquad
       a_s^{\rm m},b_s^{\rm m}\in\mathbb R,\qquad
       \lambda_s=a_s^{\rm m}+b_s^{\rm m}.
\]
Here $\sigma_1$ exchanges the two entries. This acts
on the **array readings** with the symmetry applied
before the inverse, by the same whole-list argument
as for the even mass in [Trace contrast §2](trace-contrast.md).
In particular it is not inferred from symmetry of a
single evaluated expectation. From
[Fixed period §§2,4](fixed-period.md),
$\|B_s-(h_s/h_{s+1})^2 1\|\le L^{-9/10}$
in the lowest block, increasing the ratios initially
to absorb the fixed reading constants. The main term
is in $[1/4,1]$, so both eigenvalues are positive and
the inverses are bounded by eight. Define the actual
finite matrices and fields
\[
  G_{t,r}=\prod_{s=r}^{t-1} B_s/\lambda_s,\qquad
  S_T^\pm=O^{[0]}(G_{T,0}v_\pm),\qquad
  Z_T=a_0^3 h_T^{-2}\prod_{s<T}\lambda_s^{-1}.                     \tag{1}
\]
The earlier steps are on the left in the product.
Take the initial index to include both masses.
We include the normalization and raw contact of
[Variable calibration §§1,3](../dot_variable_pair_actual_mid_and_physical_contour_sources_20261231/B7-actual-variable-schedule-charged-calibration-PlusExact-and-all-rank-contact-dec31.md).

Precisely, on a physical test $f$ the bare insertion
is
\[
       S_T^\pm(f)=Z_T a_T\sum_x f(a_T x)
         \left(\tfrac12\psi(x)^T C P_\pm\psi(x)-3\right)            \tag{2}
\]
in the ordered Majorana convention of that reference.
Equivalently it is the centered $X$ polynomial, with
the corresponding mixed contacts when other ordinary
letters are at the same position. Equation (2)
specifies a singleton. On disjoint supports no extra
cross contacts occur. To check the coefficient apply
the bare inverse:
\[
 \mathcal M_{T-1}^{-1}\cdots\mathcal M_0^{-1}G_{T,0}v_\pm
             = M_{0,T}^3 \left(\prod_{s<T}\lambda_s^{-1}\right)v_\pm .
\]
Multiplication by $a_T^4 h_T^{-2}$ gives (2).
For the subtraction the massless overlap compression
on an invertible input has $P_\pm D^{-1}P_\pm=P_\pm$.
In fact write $D=(1+V)/2$ with $V$ unitary and
$\gamma_5 V\gamma_5=V^*$. Then
$D^{-1}+\gamma_5D^{-1}\gamma_5=2$. The ordered
two-slot contraction is $-D^{-1}C^{-1}$. By
antisymmetry of $C$ the half trace on the two
spin components is $+1$ per color. On a singular
input in A the two chiral nullities are even and
their difference is a multiple of four. At least
four directions are missing, so both undivided
coefficients in this one-point equality vanish.
This proves the common A numerical subtraction even
in the presence of extra modes. On another geometry
one transports exactly this polynomial.

Since $\lambda_s=(h_s/h_{s+1})^2(1+O(L^{-9/10}))$,
the factors $h_s$ telescope and
\[
         Z_T>0,\qquad C_\epsilon^{-1}a_T^\epsilon\le
                  Z_T\le C_\epsilon a_T^{-\epsilon}.              \tag{3}
\]
Indeed each late logarithmic error is bounded by
$\epsilon\log L$ and there are finitely many early
factors. This estimate does not ensure that (1)
converges to the physical chiral generator. That
requires controlling the other eigenvalue.

## 2. The charge that can be lost in the returning arrays

We verify in this application the integer estimate in
[Charge §§1–3](../overlap_adjoint_20261205/overlap_charged_charge_dec25.md)
and [Transport §2](../overlap_adjoint_20261205/overlap_charged_transport_dec25.md).
For every fixed $b>0$ and every sufficiently late step,
uniformly in all later depths and the A periods,
\[
       |b_s^{\rm m}|\le C_b x_s^{-b-2},\qquad
       \|G_{t,s}-1\|+\|G_{t,s}^{-1}-1\|
                    \le C_b' x_s^{-b} \quad(t\ge s).              \tag{4}
\]
For the fixed history use its own column and initial
slot units. The same tail estimate holds there.

We distinguish the integer of the open argument from
the axial index of the ket on which it is evaluated.
At a step count one for a creation and minus one for
a removal. The regular projected transfers preserve
the type, and every pairing uses opposite types,
including the reversed ordering and the scalar left
by reordering. The wave, constant and kinetic resets
have integer zero. In a rectangular exterior transfer
one removes the occupied reference image before this
count. This leaves the same count on the open
arguments by the rectangular formula in Filtered charge
§1. A change of the occupied excess in an expansion
of the difference between two reference projectors
can change the integer. Such a difference requires a
changed comparison region, hence an actual deciding
seed. Indeed on the intact summand the occupied
rotations are number preserving. In the expansion
by changes of assignments a nonidentity replacement
has a flag on the support supplying that change.
On a deleted input use the zero term until the
conditions defining its admissible comparison hold.
Restoring exclusions or attaching a good test does
not cancel a compulsory factor. These are the
integer tests of Charge §1 on the complete choices
of [Physical step §§2–4](physical-step.md). In
particular retained negative tests and the ends
of sends are kept when deciding the changed
region. The repaired gauge weights and extra
read coordinates carry no fermionic slots.

Let $\eta_s$ be the anchored norm of the unmarked
regular terms of nonzero integer, before evaluating
the ket. Let $y=x_{s+1}$, $g=y^{-1/2}$ and let
$P_s$ stand here for a scale polynomial, with fixed
level constants chosen as in Physical step. Selecting
a seed costs $e_s=C_j\exp(-c_j S_y^2)$ after decreasing
the rate in Physical step §3. This holds when the
seed is required just once for a whole component,
with the same gain in the singly marked estimate.
In particular an incoming exceptional term is paid
for by its assigned flags. It is not treated as an
unrestricted wrong regular term.

By charge modulo four the unmarked terms counted by
$\eta_{s+1}$ have at least four slots. A principal
transport at zero wave costs at most
$C_j L^4(C_j L^{-3/2})^4+P_s t_{s+1}$ as a multiplier:
use the leading slot estimate of
[Inherited §2](../overlap_adjoint_20261205/overlap_occupied_inherited_dec24.md)
on every remaining end, with the same derivative
and cover reserves as in Physical step §4.
The factor for a further end is at most one,
and differentiated mean errors are in the second
summand. Changing the wave costs $P_s g$.
In a nonprincipal term distinguish a nonzero-integer
occurrence by scaling its majorant to the small
radius in the connected bound, leaving the same
radius for the other terms after dividing by two.
Undoing the scaling on that occurrence costs
$P_s\eta_{s+1}$ and on another small occurrence
costs $P_s g$. This is legitimate because deleting
all the wrong terms preserves the constrained scalar
and two-slot readings and $P_s$ absorbs the root
costs. The seed and tail cases have the corresponding
small gain. If the old norm is zero these terms are
absent. New wrong integer without any old one costs
$e_s$ as above. Thus after choosing the pre-ratio
constants, ratios and delays in that order,
\[
          \eta_s\le\tfrac12\eta_{s+1}+e_s,\qquad \eta_T=0 .
\]
For a specified integer on a marked array the
contribution from an integer change costs at most
$P_s(\eta_{s+1}+e_s)$ times its norm, by the same
distinguished occurrence bound with its marked root.

For precision, let $\delta_s$ be the larger wrong
norm of the two **unit-reading** columns, where
wrong means any output integer other than the
specified $\pm2$. At startup $\delta_T=0$ in the
centered convention. The wrong part of such a column
has its entire minimum reading zero. Indeed the reading
on constant projected arguments has pure integer,
and the opposite component of the full reading is
zero. Thus the transfer of the wrong part, before
normalization, has the extra power $L^{-4}$ of
Fixed period (1) at the next cut. These sectors
are taken in the slot coefficients before the reading.
They have the same support and cost bounds as the
original arrays. For the right part use the preceding
marked estimate. Multiplying by $L^3$ and reading
the opposite component gives
\[
     |b_s^{\rm m}|\le (C_j^*/L)\delta_{s+1}
                        +P_s'(\eta_{s+1}+e_s).
\]
To restore a unit column, divide by the diagonal
coefficient of $B_s$ and subtract the opposite
**already normalized** column times the ratio of
the off-diagonal to the diagonal. This is the
identity $U_s B_s=L^3\mathcal T_s U_{s+1}$ on
the two columns. The entire opposite column has
the bound chosen before $L$ in Fixed period §2.
This yields
\[
              \delta_s\le\tfrac12\delta_{s+1}
                               +P_s''(\eta_{s+1}+e_s).
\]
An endpoint decrease of the slot norm only improves
these estimates. The fixed-order constants of
neighboring widths can be included in the same
initial delays. Indeed $S_y=\exp((\log\log y)^2)$
and the spare exponential after the required seed
beats all fixed powers of $y$ and the scale
polynomials, also after the finite losses in the
last two estimates. As usual impose at stage $j$
the finitely many tail requirements through $b=j$.
For fixed width the same claim follows directly as
$y\to\infty$. This proves the first bound of (4)
by two geometric sums, using monotonicity of $x_s$.
Since $x_{s+1}-x_s$ is bounded below and
$B_s/\lambda_s-1=b_s^{\rm m}(\sigma_1-1)/\lambda_s$,
the absolutely summable norm bounds for each
factor and its inverse imply the second estimate.

## 3. Identification before squaring

Use the indicated reference units in (1) throughout,
absorbing fixed changes of the initial spin units in
the reference basis. Write $S^\pm$ for the physical
fields represented by (2). They exist along the
selection of [Volume currents](volume-currents.md)
and are nonzero. In fact every finite prefix of the
reading matrices has a limit on this selection
(take joint subsequences as for the other columns).
Equation (4) gives the same limit for (1) as for
those prefixes followed by removal of the prefix
cut. This argument works for the inverse too. The
columns give actual independent fields by Volume
currents (9). One can replace the converging vectors
by their limits in any fixed separated word by
multilinearity and the uniform bounds there.

On $f((x-z)/a_j)$, in the moving coordinates of
[Thin frame §§3,5](thin-frame.md), the directions of
these two fields tend respectively to $v_+,v_-$
**with the same scalar multiplier**. Indeed
$a_0^4{\cal L}_{j,0}G_{T,0}$ is
\[
       \frac{a_0^4}{M_{0,j}\prod_{s<j}\lambda_s}\,G_{T,j}.
\]
The auxiliary free-to-reading matrix on the masses is
$h_j^2 1+O(e^{-2(1+\log\log x_j)^4})$. There is no
lower positive field, free contraction to a number
in this character, or additional mass lost to an
equation of motion. The equivariant change in
Filtered charge §2 tends to the identity. Divide
the displayed scalar by $h_j^2$ and apply (4),
first at fixed $j$ through both physical limits,
then as $j$ grows. This proves the assertion.

Choose the orientation in which $v_+$ is the free
chiral mass. By [Current descent §2](current-descent.md)
the joint kernel of the two dotted charges on the
physical masses is a line, tending to the free
chiral line in these coordinates. For any *fixed*
combination $u S^++v S^-$ the limiting direction
is that of $u v_++v v_-$. Therefore
\[
     \varphi=S^+,\qquad \bar\varphi=S^-,\qquad
     \bar q_{\dot\alpha}\varphi=q_\alpha\bar\varphi=0 .             \tag{5}
\]
This also fixes the scale of the spinors obtained
by descent. The argument would fail for two merely
separately nonzero limiting directions with no
control of their relative sizes.

For the comparison put superscripts 1 and 2 on the
two prescriptions (fixed and increasing) and use
matched bare ends. With any fixed positive initial
unit conversions included in the $Z$'s, let
$c_{d,N}=Z^1/Z^2$. It is the exact factor on **each**
pure insertion by (2). It is also precisely the factor
on the parity-even reference sums, since every $G$
fixes $v_++v_-$. By the Hermitian forms in
[Fixed period §4](fixed-period.md) and the uniform
comparison of Volume currents (9), these positive
ratios have bounds above and away from zero in the
successive limits. They converge to $c>0$ on the
same selection as the comparison on that sum.
Consequently
\[
     S^{1,\pm}=cS^{2,\pm},\qquad
     m=c(\varphi+\bar\varphi),\qquad \xi^1=c^2\xi^2 .               \tag{6}
\]
Here $m$ is the fixed-history mass used in Current
descent (1). In particular (6) transfers the
logarithmic normalization and any two-insertion
floor in the indicated units. It uses neither
a termwise identification of different beta
trajectories nor a comparison of infinite products
over unlike block ratios.

## 4. Exact ordinary reading and its sign

Let $f,g$ be smooth nonnegative integral-one tests
in disjoint balls in a short physical chart. Denote
the positive gauge integration, including the
cutoff factors, by $d\mu_{\rm g}$. Write $\mathcal Z_A$
for the unmodified vacuum integral including its
massless Majorana polynomial. Orient the signed
integer as $k=(n_+-n_-)/4$ with complex nullities
$n_\pm$. With $E$ a quaternionic isometry from two
lines onto the pure plus kernel, put $H_f=E^* f E$
using values $f(a_T x)$, and $\tau=\operatorname{Tr}_{\mathbb C}/2$.
Then
\[
 \xi=\omega(\varphi(f)\varphi(g))=
 \lim_i\lim_N
 \frac{(Z_T a_T)^2}{\mathcal Z_A}
 \int_{(n_+,n_-)=(4,0)}
    \operatorname{Pf}'(CD)
    \left\{(\tau H_f)(\tau H_g)-\tau(H_f H_g)\right\}
       \,d\mu_{\rm g}\ \ge 0.                                        \tag{7}
\]
We use the positive paired orientation on the
nonzero space, including the same fixed normalization
as the empty reading. The order of limits is the
one in §3. In particular $T$ is the depth matched to
$N$, and $i$ labels the retained A periods.

Indeed on an invertible input the same-chirality
propagator is local by §1. After centering there are
no same-site contractions left, and the two supports
are disjoint. With a minus null vector the top
exterior component cannot be filled. For a pure
plus kernel the multiplicity rule and the four
available arguments leave only complex rank four.
All arguments must enter the kernel, so neither a
subtraction nor a contraction remains. The two
quadratic forms then give the mixed coefficient of
the determinant on two quaternionic lines. Diagonalize
$H_f$, writing its entries as $u,v\ge0$. In the
resulting paired basis the off-diagonal blocks of
$H_g$ miss one partner when wedged against either
diagonal line. The coefficient is thus
$u(H_g)_{22}+v(H_g)_{11}\ge0$, which proves (7).
For the reduced Pfaffian sign, turn on a positive
real mass in the full paired polynomial and read
its first nonzero coefficient. Each missing line
supplies its mass factor, and the remaining factors
come in conjugate pairs or are positive real, as in
[Pair §1](../mass_gap_20261227/gap_twisted_pair_dec27.md).
This proof also applies to the single-plane magnetic
twist of [Magnetic denominators §2](magnetic-denominators.md).

By (5) and Current descent, each derivative of
$\varphi$ is a linear combination of dotted
variations of $\Lambda$. The separated Ward identity
of [Common domain](common-domain.md) makes each
derivative of the physical A pair vanish off the
diagonal. That set is connected and the kernel is
smooth there by [Plane tests](plane-tests.md). Thus
(7) reads the pointwise separated square in these
units for every such pair of profiles. This makes
no assertion about its diagonal distribution.
Nonnegativity would allow the entire integral in
(7) to go to zero after division. A strictly positive
floor in a different geometry must also be
transported to A before it can decide this question.
