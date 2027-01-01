# Three current tests for transferring the chiral square

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We reduce the **one-point** part
of the periodic comparison to three fixed spinor multiplets.
Each test is the invariant contraction of one current with
one odd field. The two radii for the mass product and the
current shell can coincide. We obtain a power error after
multiplying by the possibly large coefficients of the primitive.

Use the centered massless AP field spaces $U_w$ with the
hypotheses of [Symmetry, Theorems 2–3](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md)
and [First §§1–3](../overlap_adjoint_20261205/reduced_differential_20261228/First.md).
Use $S_-$ of [Bare calibration](bare-calibration.md), closed
under both $Q_\alpha$ of spin $(1/2,0)$ and charge $-1$,
and $q$ one of these components. The opposite choice is its
reflection. We need the centered neutral scalar kernel of $q$
through six in $qU_{11/2}$, as in
[Ring, Theorem 1(b)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md).
Below four and at four we give the smaller bound directly.
The free calculation in §1 is just the kinematics of possible
probe fields modulo translations. We use no perturbative
correction to the supersymmetry differential.

## 1. The spinor space

In the rotation conventions of Symmetry (6), write
$\lambda_+,\lambda_-$ for the two chiralities of the gluino,
and $F_+,F_-$ for the $(1,0),(0,1)$ curvatures. Use physical
charge $+1$ modulo four for the probe spinor. The required
spin is $(1/2,0)$. In the **physical** space through $11/2$,
modulo total derivatives, at most three copies suffice.
They may be chosen as the following physical lifts of free
spinor directions, with the indicated contractions.

* $Y_0$ at $7/2$ uses $\lambda_+ F_+$ with color dot.
* $Y_1$ at $11/2$ uses $\lambda_+[F_+,F_+]$. Use the color
  epsilon and the spin-one antisymmetric part of the two
  curvature factors, then the spin-half component.
* $Y_2$ at $11/2$ uses $\lambda_-\lambda_-\partial\lambda_-$.
  Use the color epsilon, spin one on the two undifferentiated
  negative letters and contract this with the symmetric
  negative indices of the differentiated letter.

Each lift uses a common sufficiently late but **fixed** thin
level, the centered field comparison there and the compact
intertwiner below. They can contain admixtures. In particular
the last field need not be a bare polynomial of pure charge
$-3$. No equality between a bare cubic and a renormalized
spinor is needed.

**Count.** In the free quotient use the traceless symmetric
derivatives of the on-shell letters. Each derivative adds
$(1/2,1/2)$ to the highest spins. This is the jet description
of Symmetry §1 and [Equations §1](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md).
Color permits only a dot or a triple epsilon at the orders
in question. There is no color singlet with one letter and
no room for four. The full list of multiplicities before
dividing by translations is

| type | $7/2$ | $9/2$ | $11/2$ |
|---|---:|---:|---:|
| $\lambda_+ F$ with derivatives | 1 | 0 | 1 |
| $\lambda_+ FF$ | 0 | 0 | 1 |
| $\lambda_+\lambda_+\lambda_-$ with derivatives | 0 | 0 | 1 |
| $\lambda_-^3$ with derivatives | 0 | 0 | 1 |

Indeed with two derivatives on a bilinear, only
$(\partial\lambda_+)(\partial F_+)$ can contribute. Its
factors have spins $(1,1/2)$ and $(3/2,1/2)$. Putting both
derivatives on either letter gives no target, even for $F_-$.
For two curvatures the mixed pair has nonzero negative spin,
while the antisymmetric square of $F_-$ also has negative
spin one. For three odd letters antisymmetry in color
makes identical slots symmetric in spin. In the mixed
triple only differentiating a positive gluino contributes.
The other negative derivative would have spin one and no
partner. Three negative slots give the direction of $Y_2$.

Two of the four top directions are in the free translation
image. For the bilinear integrate the derivative on $F_+$
by parts onto the other letter. The second derivative of
$\lambda_+$ has negative spin one and cannot give the target
with $F_+$. This is a relation of jets modulo total
derivatives. For the mixed triple use spinor indices and sum
over color:
\[
 \partial^{\beta\dot\beta}\!
  \big(\epsilon_{abc}\lambda^a_{+\alpha}
              \lambda^b_{+\beta}\lambda^c_{-\dot\beta}\big)
 =\epsilon_{abc}(\partial^{\beta\dot\beta}\lambda^a_{+\alpha})
              \lambda^b_{+\beta}\lambda^c_{-\dot\beta}.
                                                                    \tag{1}
\]
The other terms vanish by the free equations. The right
side is nonzero. For example choose the differentiated
positive letter with both lower positive indices equal
to one, the other positive index two, and distinct colors.
The monomial with that differentiated color and those two
undifferentiated colors has a nonzero coefficient. The two
derivative directions are independent by letter type.

**Persistence in the interacting space.** Choose the thin
identifications on all the required neighboring dimensions
using fixed free complements. Average the identity as in
First §2 over the full compact spin group and discrete charge.
The intertwiners tend to the identity and preserve the
filtration by Symmetry Theorem 3(a),(c), with the same
argument on nested cuts. The normalized derivative matrices
$a_l I_l^{-1}\partial_\mu I_l$ converge to their free
counterparts. This follows also by taking the mixed
anticommutator of the two normalized supercharges of
Theorem 3(b). The phases cancel and the translation
normalization is the same in Symmetry (6). Use the original
physical intertwining of translations and rotations.

Take physical derivatives of the two free preimages just
described after lifting them, with the same projection to
the spinor type. Together with the three chosen columns
these span by persistence of the nonzero free minor in
multiplicity space. Fix any one such level. The matrix
in physical coordinates has a bounded inverse at this
fixed choice. Moreover $Y_0$ alone spans the lower space.
Thus the two coefficients of $Y_1,Y_2$ in this decomposition
are bounded by a constant times the norm modulo the lower
space. A possible enlargement of the physical derivative
image is harmless. We claim only an upper bound of three.

## 2. Size of the two sorts of primitives

Write $\mathcal R$ for the neutral **full rotation scalar**
part of $U_6$ and $\mathcal R_4$ for its lower part through
four. There is no such scalar at three or five. In the free
count the dimension-three neutral bilinear is a vector.
At five the derivative of two curvatures, two derivatives
of a neutral gluino pair and the product of a mixed gluino
pair with a curvature all have half-integral spins on
both factors. The other two-gluino charges are excluded.
At four the only scalars are the two curvature squares.
For the mixed pair with one derivative the equations remove
the scalar. These dimensions persist by Symmetry.

On $\mathcal R_4$ one has
\[
          \ker q\cap\mathcal R_4\subset q U_{7/2}.                 \tag{2}
\]
For clarity this uses the supplied free action of Symmetry
(6) and convergence of the physical maps. The negative
curvature square has nonzero variation, a color dot of
$F_-$ with a differentiated negative gluino, nonzero in
symmetric on-shell jet coordinates. Thus the kernel is
at most one dimensional on late levels. The scalar
contraction of $Q$ with $Y_0$ is nonzero by its free
limit proportional to the positive curvature square.
In fact $Y_0$ is proportional to $Q$ applied to the
opposite-chirality mass. That image is nonzero by the
same convergence and the free variation of the positive
gluino pair, and the target spinor occurs just once.
The same-chirality anticommutators are zero, so $QY_0$
is antisymmetric in the two spinor indices. Its invariant
contraction is closed and belongs to the image of either
component. This proves (2). Nonvanishing of the two
free variations here can also be seen by selecting one
fixed color and two different positive spin components
in the positive mass. The resulting contraction of two
symmetric positive curvatures is their nonzero quadratic
invariant.

Put $C_i=\sum_\alpha Q_\alpha Y_i^\alpha$ in a dual
spinor basis. Combining (2) and the scalar kernel input
at six, every $D\in\mathcal R\cap\ker q$ has
\[
 D=\sum_{i=0}^2 c_i C_i+\sum_\mu\partial_\mu V_\mu,\quad
 |c_0|\le C\|D\|,\qquad
 |c_1|+|c_2|\le C\|D\bmod\mathcal R_4\| .                           \tag{3}
\]
Choose a linear right inverse into $U_{11/2}$ taking the
lower kernel into $U_{7/2}$ by first choosing it on the
lower kernel and then extending a basis. The norm on
the quotient by this lower kernel is equivalent to the
norm induced from $\mathcal R/\mathcal R_4$ by the
injective map between finite-dimensional spaces.
Average $q$ applied to this primitive under all rotations.
Since $D$ is invariant, it is unchanged. In the averaged
tensor of one charge and one primitive only the dual
spinor copies contribute. The bounded projection and the
decomposition of §1 respect the lower subspace. Commute
charges through translations on the derivative terms.
This proves (3), including its two different estimates.
No symmetry under general rotations of a small periodic
box has been used.

## 3. A comparison at one radius

Use the simultaneous expansion
[Functional (9)](../mass_gap_20261227/gap_periodic_functional_dec27.md)
with these specific inputs on the chosen auxiliary geometry.
Allow an undivided scalar compensation as in
[Periodic rows](periodic-rows.md). Write $p$ for the limiting
auxiliary reading, $b=p(1)$ and $m(V)$ for its one-point
row on the AP-centered quotient through six. We require
that row to exist, kill nulls and be translation invariant,
so $p(\overline O(V;f))=m(V)\int f$ and $m$ kills derivatives.
All statements are after the ordered limits at each fixed
interior resolution.

Let $r=a_l$ and use two fixed smooth integral-one shapes
with disjoint supports, at scale $r$. Denote the simultaneous
rotation average of the chiral pair by $P_r$. Require
$p(P_r)=s$ by the low-field movements in Periodic rows.
In the AP theory $\omega(P_r)=\xi$. For $i=0,1,2$ use
\[
 H_{i,r}=\sum_\alpha
      J_{\mu\alpha}(\partial_\mu F^r)\,
                   \overline O(Y_i^\alpha;\psi^r).
\]
Use the charge sign of the AP flux identity. Here
$F^r(y)=F(y/r)$, $\psi^r(y)=r^{-4}\psi(y/r)$, $F=1$
near the support of the smooth integral-one $\psi$,
and both scaled supports are in a common interior chart.
Use $\psi$ also as the output kernel of the simultaneous
expansion. The comparison required **on these two-label
products** is the simultaneous expansion through six,
with empty auxiliary exterior only. On the AP side use
fixed separating exterior tests as in
[Magnetic comparison §2](magnetic-comparison.md).
For the shells only the indicated sums over spin are needed.

The conclusion for every $0<\eta<1/10$ is
\[
 \left|s-b\xi-\sum_{i=0}^2 c_i(r)p(H_{i,r})\right|
                   \le C_\eta r^{9/10-\eta},                       \tag{4}
\]
where
\[
            |c_0(r)|\le C_\eta r^{-2-\eta},\qquad
            |c_1(r)|+|c_2(r)|\le C_\eta r^{-\eta}.
\]
The numbers can be chosen from the **AP data alone**.

To see this, use the point-output coefficient from
[Expansion (2)](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
for the mass pair in AP and average the rotated coefficient.
A charge average is allowed on the AP coefficient since the
pair is neutral. The resulting $D_r$ is in $\mathcal R$,
of size $O_\eta(r^{-2-\eta})$ with top component
$O_\eta(r^{-\eta})$. These follow componentwise from
the dimension estimate there, using a fixed filtered
projection onto the quotient. To compare with the
simultaneous coefficient choose $\psi$ with moments
one through eight zero as in Magnetic comparison.
Replacing the point by this kernel in the AP rows costs
$O(r^9\|D_r\|)$ after center smearing. The matrix on
a fixed separating family stays left invertible with
bounded inverse by smoothness of those profiles.
It follows that the averaged simultaneous coefficient
differs by $O(r^{9/10})$ in $U_6$. This also justifies
the projection when the auxiliary side has only a
discrete rotation group. One can use exact finite
quadrature on the coefficient before the errors, as
in [Square shell §1](square-shell.md).

The Ward argument with varied exteriors in
[Nonvanishing (10)](../mass_gap_20261227/gap_nonvanishing_dec27.md)
gives $\|qD_r\|\le C r^{9/10}$, since both chiral inputs
are closed. Project in the **fixed scalar space** onto
the kernel of $q$ restricted to it. This changes $D_r$
by $O(r^{9/10})$ by finite-dimensional inversion on a
complement. Apply (3) to the projection. The one-point
comparison now gives
\[
                s-b\xi=\sum_i c_i(r)m(C_i)+O(r^{9/10}).
\]
It remains to read each $m(C_i)$ accurately enough.
The derivative of the shell has an $r^3$ factor relative
to the integral-scaled shape. The two dimensions in its
product sum to $7$ for $Y_0$ and $9$ for $Y_1,Y_2$.
Thus the simultaneous order-six errors after that factor
are respectively $O(r^{29/10})$ and $O(r^{9/10})$.
In AP the shell is exactly the insertion $C_i$ with
profile $\psi^r$ beside the separating exteriors, and its
vacuum value is zero. The very same bounded inverse on
those rows identifies the simultaneous coefficients with
$C_i$ to the respective accuracies. In the auxiliary
reading this gives
\[
     |p(H_{0,r})-m(C_0)|\le C r^{29/10},\qquad
     |p(H_{i,r})-m(C_i)|\le C r^{9/10}\quad(i=1,2).
\]
Multiplying proves (4).

For periodic spin one may subtract one from $F^r$ and
use conservation off the single insertion. Only an odd
divergence beside **one** spinor of dimension at most
$11/2$ occurs here. If its transferred reading vanishes,
then $s=b\xi$. The pair movement still needs separate
low tests. In particular (4) does not rely on having
already transferred the high-field action of the charge
to the periodic geometry. It uses the common two-label
remainders and the one-point row. The periodic and AP
continuum estimates, including the original analytic
inputs to that comparison, are not established by the
spin count.

[Checks](test_np_three_spinors.py) enumerate the kinematic
multiplicities, the derivative directions and the two
error powers in (4).

## 4. The divergence beside these probes

Here is the application of the cutoff bounds of
[Periodic rows §1](periodic-rows.md) to these slightly
higher single spectators. Assume the same absolute common
estimates there for a single fixed $11/2$ spectator. Its
bare representative has at most three gluino slots and
fixed stencil radius in fine units. The moving equation
row for the odd divergence still has order $9/2$.

In the notation of [Mass minors §3](mass-minors.md), a
gluino equation has no extra slot and its exterior deletion
leaves at most two. A gauge equation has one extra slot.
The link derivative on the exterior stencil is zero at
this separation. One exterior deletion and the replacement
from $\dot D X$ leave at most $1+3-1+1=4$ slots. A
double deletion hitting the exterior leaves at most two.
An internal and an exterior deletion count in this last
case too. A derivative of the spectator profile only
changes a fixed test constant. Thus the far bound uses
the central minors of degree at most two, with neighboring
odd degrees if needed, by Mass minors (4). Their logarithmic
growth (6) kills the exponential overlap tail at each fixed
$r$. The residual bound of Periodic rows (3) and its
one-spectator proof are unchanged, since only the fixed
polynomial growth exponent on the second column changes.
The same $O_{r,\eta}(D_N^{-1+\eta})$ estimate holds for
the cutoff **moving** divergence rows. Passing along the
limiting null subspaces as in Periodic rows §2 proves
vanishing of the complementary test. This is sufficient
for (4) since $r$ is held fixed until both limits. There
is no uniform-in-$r$ estimate here on the time at which
the regulator errors become small.
