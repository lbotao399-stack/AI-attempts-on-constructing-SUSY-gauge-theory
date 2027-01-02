# Identification of the physical functional

OpenAI Codex, 2027-01-01. B09, B10. Apply
[the common-family criterion](../../research/overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md)
to [the octet continuation](continuation.md) and
[its reflected tests](reflection.md).

## 1. The family

First choose the large ternary $L$, centre and $n_0$ of
trajectory and vacuum. Use the depth subsequence, periods
$d=3^i$ and **single** interior target $x_*$ of vacuum §4
with the delays of continuation §3. Put
\[
 a=(n_0 L^N)^{-1},\quad n=d/a,\quad
 \beta=\beta_N(x_*)-6\kappa,\qquad m=0.
\]
Here $\beta_N$ and the wave parameters solve trajectory
(2)–(3). In particular $\beta$ is positive and its slope
per $\log(1/a)$ is $27/(4\pi^2)$ including the signed
octet contribution. At every such regulator take the linear
functional on ordered insertions
\[
 {\cal I}(P)=\frac{\int dU\,G_\beta(U)
     \int d\lambda\,e^{\lambda^T CD\lambda/2}
                  {\bf E}_{\rm aux,meas\mid U,\lambda} P}
       {\int dU\,G_\beta(U)\operatorname{Pf}(CD)}.                  \tag{1}
\]
The inner operation means the normalized substitutions,
conditional draws and finite exterior kernel integrations
specified below. It fixes 1. In particular it is not
a conditional probability on fermions.

| Choice | Use in (1) and the limits |
|---|---|
| Gauge | Periodic SU(3) links with product Haar, full convolution and real fundamental character of finite §1. All supported components, $\theta=0$, true fundamental lines. |
| Spin | AP around every axis. On designating one time axis this is ordinary thermal gluing with spatial AP spin. Keep the full temporal holonomy. |
| Fixed side | Take $N\to\infty$ first. All four periods have physical length $d$. |
| Whole space | Increase $d$ after the fixed-side limits with fixed compact probes. Temperature $1/d$ goes to zero with growing spatial side. |
| Other prescriptions | Periodic time gives parity gluing and is unused. Thermal gluing with spatial periodic spin is also unused. The fixed-spacing spatial limit of spatial §4 and the auxiliary window of reflection §5 supply no value of (1). |
| Background | No sum over two-form flux. The response with a prescribed flux in flux §§1–6 uses its own corrected faces, without dividing by a twisted vacuum. |

These are gluing prescriptions. They presume neither an
injective transfer at fixed spacing nor supersymmetry
of a finite thermal trace.

## 2. Physical mass and bounds at the selected point

At every $i,N$ the three hatted numerators vanish by
calibration and conditioning, while their hatted determinants
have modulus at least $\eta^2$. The numerator here includes
the full defect, and all distance prescriptions use (1).
The point zero is in the original mass domain. Charged
§§1–5 gives a local mass coordinate $f(u)$
in the integrated effective action, where $m=b_N u$ and
the physical scalar is $2f$. It supplies the uniform
bound $M_f$ on a fixed smaller disk $r_*$ and
$|f'(0)-1|\le1/4$ with or without refitting both kinetic
readings. For $|u|\le r_*/2$ the derivative tail from
order two on is at most $8M_f |u|/r_*^2$ by summing
$\sum_{k\ge2}k(|u|/r_*)^{k-2}$. Shrink to a fixed disk
where this is at most $1/4$. Integration of $f'-1$ along
the segment gives
\[
 \tfrac12 |u-v|\le |f(u)-f(v)|\le\tfrac32|u-v|.
\]
The same estimate holds on locally uniform limits.
Compact subsequences there follow from Cauchy on smaller
disks and diagonal extraction. No oddness was used.
The exact three Ward readings equal $2 f Q$ with their
own nonzero factors on the regulator-dependent disks
of charged (4). Only their common zero is used. In
particular no determinant inverse occurs in the wave
columns, source radii or Gram estimate.

The collar gives $H^2\ge1/2$ and geometric tails with
$q=97/98$ at the very links in (1). The integration of
regular and exceptional entries retains these links in
the bare ket. The coarse estimates use the stationary
graphs on their own arrays. On the compact physical
source balls of continuation §2 the normalized bound
is continuation (2), and reflection (2) tends to zero
at fixed $d$ with these same rescalings. It uses a heat
integral at a separate fitted mass only after matching
the words at the moving birth. The factor $2^{-(N-t)}$
there is paid against $\exp(C A_t)$ after removing both
extensive scalars. The original (1) always has $m=0$.
This is the joint domain for the elementary fields,
measured gauges, observed auxiliary histories and the
subtracted current and pair profiles. Further composite
extensions are separate obligations.

## 3. Equality on coefficients

At fixed links and gauge draws first include unrestricted
bare coordinate sources. For measured sources $\xi_i$
let $A\xi=\sum T_{3^i}^T\xi_i$ and use the exact $J(\xi)$
of block §3. For auxiliary rows use the composition of
the real columns in the order in which they are observed.
Let $B^T\zeta$ denote the sum of their bare pullbacks.
Then before any contact corrections the polynomial is
\[
 J(\xi)P_0(\rho+A\xi+B^T\zeta;U).
\]
Here $\rho$ denotes the bare source. A row at two
resolutions uses their shared fine ancestors in this
formula. To see the equality apply block §2 from the
last noise back and substitute each auxiliary row as
a linear form. This gives precisely the displayed
argument even where two pullbacks use the same site.
All higher coefficient products are obtained by new
labels, with the sign of finite §4. Scalar multipliers
on the full joint data remain inside the same integral.

Write $v=\rho+A\xi+B^T\zeta$. The fully centered version
is obtained with $J^{-1}\exp(-v^T C^{-1}v/2)$. The
partial versions follow by undoing the specified pairs.
In particular leaving the common measured noise, ordering
equation rows first and subtracting their self-pair
gives births (1)–(2). Raw incident pairs give births (3).
Every correction is a finite exponential with constant
term one. A differentiated row, including an equation
row, is a specialization of the unrestricted coordinate
reading. For products with renormalized columns use
matching §1 at $t$, including the masks, the two-profile
preimage of collisions (1) and the total scalar Taylor
subtractions through order three of collisions §2.
The scalar and pair coefficients are those computed
from the original fitted list. Their insertion into
the heat comparison leaves them unchanged. The centered
operator convention is occupied §§1–3 on this polynomial
by complementary coefficient extraction. Thus there
is no positivity comparison of an unsubtracted word
with a subtracted one. If only current labels and
fixed auxiliary data remain, the microscopic convention
has the vanishing difference of matching §3.

The gauge integration at a stop is an exact disintegration
of (1). Each normalized conditional law integrates to one
on an unused branch. Repair §4 uses the same clipped
fine frame in the comparison and the substitution, with
the bare state restored there. Components and kinetic
carry all differences with the scalar taken outside.
At a stop $s$ the denominator of the reduced reading
is exactly $e^{-u_s}{\cal Z}$ because the empty list
has those same integrations. Repeated measured readings
give continuation (1) by coefficient extraction with
the pulls performed before projection of the links.
This proves equality for every coefficient, before any
large-volume or small-spacing estimate. In particular
the kernel top wedge is compulsory as in continuation §4.
An unsaturated singular fibre can contribute zero
vacuum while its saturated source still contributes.

## 4. Axial compatibility

On the centered polynomial in §3 rotate **coordinate**
sources before taking the specified linear combinations.
All $T_i$ and $B$ commute with chirality on their endpoints.
Flux §6 and block §3 give the factor $e^{i\alpha\nu}$
in each fibre. At $\alpha=\pi/3$ it is one on all
components of (1), including those with excess $\pm6$.
The centered selection after summing these components
is modulo six. At nonzero background the common factor
would be $z^{q(b)}$. Conjugate this action back by the
exact contact factors in §3 for partial and raw words,
keeping the derivatives on every incident pair. Equivalently
differentiate at the bare slots by block §3, which retains
$\nu$ and the mass defect in the fibre. Thus the zero
mass used in the selection is the root of §2, including
on the exceptional entries. The pair counterterms use
both signed charge-two coordinates as required by this
action. Gauge projection and the conditional draws commute
with the coordinate operation. The heat integral need
not have this symmetry. Taking the Gram lower bound back
to (1) before using the selection suffices.
