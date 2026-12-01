# E01: all local spinor channels for the actual thermal Wilson model

This packet uses the single model in `../scope_and_packets.md`. The
following is a classification of **local gauge-invariant polynomial
mixing operators through engineering dimension 9/2**. It is not a
classification of nonlocal winding observables, nor a claim that a
coefficient allowed by symmetry is actually generated. In particular,
the final residual classes are candidates for symmetry breaking;
calling either one an actual anomaly requires a consistency and
renormalization argument not supplied here.

## 1. Actual symmetry and complete field content

Take equal spatial periods, periodic spatial gluinos, and antiperiodic
temporal gluinos. The time coordinate is denoted by 0 and the spatial
coordinates by 1, 2, 3. The signed coordinate group preserving this
spin structure consists of all signed permutations of the three
spatial coordinates and an independent reversal of time. Its order is

\[
 3!\,2^3\,2=96.                                           \tag{1}
\]

A permutation exchanging time and space is not in this group. The
center background is set to its physical value one for this table.
The local table is unchanged if a covariant external center background
is carried along as a spurion.

The Euclidean gamma matrices obey
`gamma_mu gamma_nu+gamma_nu gamma_mu=2 delta_mu_nu`.
The existing charge matrix obeys `C^T=-C` and
`gamma_mu^T C=-C gamma_mu`. Products with distinct ordered indices are
written `gamma^{mu nu}=gamma_mu gamma_nu` and
`gamma^{mu nu rho}=gamma_mu gamma_nu gamma_rho`; repeated indices in
these antisymmetric products give zero. A single-axis reflection has
a spin lift proportional to `i gamma_5 gamma_mu`, chosen so that
`S^T C S=C` and `S gamma_nu S^{-1}=R_nu^rho gamma_rho`.
Products of these lifts and the ordinary spin lifts of spatial
rotations implement (1). Their central signs cancel in every
intertwining equation below. They have determinant one, so the finite
Majorana measure is unchanged. Applying the coordinate map to a
section on the temporal double cover preserves its antiperiodicity;
this gives the transformation on seam-crossing links and sites
without discarding a seam sign.

The Wilson action has gluino parity, `lambda -> -lambda`. Its Wilson
term breaks the axial phase symmetry. Charge conjugation of the
adjoint SU(2) field is the Majorana reality condition, and fundamental
SU(2) conjugation is an inner color transformation; neither supplies
an additional exclusion of the channels below. A current divergence
is odd in the gluino. With an odd current source its source coupling
is even. All the channels listed below have exactly this parity.

The field dimensions are `dim(lambda)=3/2`, `dim(F)=2`, and
`dim(nabla)=1`. There is no auxiliary field in this regulator.
The color trace of one adjoint gluino and of all of its covariant
derivatives vanishes. Thus there is no gauge-invariant spinor of
dimension 3/2 or 5/2. At dimensions at most 9/2 the only possibilities
are `F lambda`, one derivative of `F lambda`, and three gluinos.
For SU(2) the two-field color contraction is its invariant quadratic
form and the three-field color contraction is its alternating tensor.
This exhausts the color choices; the symmetric cubic invariant is
zero.

## 2. The two dimension-7/2 operators

The complete list is

\[
 \sum_i\gamma^{0i}\operatorname{tr}(F_{0i}\lambda),
 \qquad
 \sum_{i<j}\gamma^{ij}\operatorname{tr}(F_{ij}\lambda).
                                                               \tag{2}
\]

They are independent electric and magnetic contractions. A gamma-five
multiple has the opposite parity under a single-axis reflection and
does not mix with a true spinor current divergence. Multiplication of
either operator in (2) by the scalar bare mass gives its dimension-9/2
mass descendant. These two descendants are kept at nonzero mass;
they are not additional derivative contractions. A power-divergent
coefficient multiplying either operator in (2) is allowed by the
actual thermal group. No equality of those coefficients is inferred
from an absent time-space exchange symmetry.

In this engineering-dimension statement the mass spurion is `m/a`,
where `m` is the dimensionless parameter of the finite Wilson matrix.
The curvature and derivative in the local continuum-jet table are
likewise in physical units. The finite-cutoff Ward identities keep
the original dimensionless `m` and lattice differences explicitly.

## 3. All twelve derivative operators before any quotient

The following labels name the displayed full operators. In the left
column the derivative acts on curvature, and in the right column it
acts on the gluino. The color trace, displayed spinor matrices and all
summed terms belong to each definition.

| Label | Derivative on curvature | Label | Derivative on gluino |
|---|---|---|---|
| A1 | `sum_i gamma^i tr((nabla_0 F_0i) lambda)` | B1 | `sum_i gamma^i tr(F_0i nabla_0 lambda)` |
| A2 | `gamma^0 sum_i tr((nabla_i F_i0) lambda)` | B2 | `gamma^0 sum_i tr(F_i0 nabla_i lambda)` |
| A3 | `sum_ij gamma^j tr((nabla_i F_ij) lambda)` | B3 | `sum_ij gamma^j tr(F_ij nabla_i lambda)` |
| A4 | `sum_(i<j) gamma^0ij tr((nabla_0 F_ij) lambda)` | B4 | `sum_(i<j) gamma^0ij tr(F_ij nabla_0 lambda)` |
| A5 | `sum_(i<j) gamma^0ij tr((nabla_i F_0j-nabla_j F_0i) lambda)` | B5 | `sum_(i<j) gamma^0ij tr(F_0j nabla_i lambda-F_0i nabla_j lambda)` |
| A6 | `gamma^123 tr((nabla_1 F_23+nabla_2 F_31+nabla_3 F_12) lambda)` | B6 | `gamma^123 tr(F_23 nabla_1 lambda+F_31 nabla_2 lambda+F_12 nabla_3 lambda)` |

Here `i,j` run over all three spatial directions; terms with equal
antisymmetric curvature indices are zero. No time-space identification
is made. The table contains six independent Clifford contractions for
each position of the derivative.

For completeness, let `R` run over the 96 real coordinate matrices in
(1). The character of the Clifford endomorphisms is `det(1+R)`, and
that of two-forms is `[(tr R)^2-tr(R^2)]/2`. The exact averages are

\[
 \frac1{96}\sum_R\det(1+R)
   \frac{(\operatorname{tr}R)^2-\operatorname{tr}(R^2)}2=2,
 \tag{3}
\]

\[
 \frac1{96}\sum_R\det(1+R)\operatorname{tr}R
   \frac{(\operatorname{tr}R)^2-\operatorname{tr}(R^2)}2=6.
 \tag{4}
\]

The displayed two and six contractions are linearly independent: the
first three derivative contractions have Clifford degree one, with
respectively a temporal derivative, a temporal output vector, and
entirely spatial indices; the last three have degree three, with
respectively a temporal derivative, a temporal curvature index, and
entirely spatial indices. Distinct test curvature jets separate them.
Equations (3) and (4) therefore prove completeness, including possible
Clifford-degree-three partners. The exact group enumeration is replayed
in `verify_wilson_ward.py`.

## 4. The cubic gluino operator and its complete Fierz reduction

For this paragraph, superscripts `a,b,c` are adjoint color labels and
the full four-component spinor is kept in each factor. Define the four
raw invariant expressions

\[
\begin{aligned}
 O_T&=\epsilon_{abc}(\lambda^{aT}C\gamma_0\lambda^b)
                         \gamma_0\lambda^c,\\
 O_S&=\epsilon_{abc}\sum_i(\lambda^{aT}C\gamma_i\lambda^b)
                         \gamma_i\lambda^c,\\
 O_E&=\epsilon_{abc}\sum_i(\lambda^{aT}C\gamma^{0i}\lambda^b)
                         \gamma^{0i}\lambda^c,\\
 O_B&=\epsilon_{abc}\sum_{i<j}(\lambda^{aT}C\gamma^{ij}\lambda^b)
                         \gamma^{ij}\lambda^c.
\end{aligned}                                                   \tag{5}
\]

Their exact identities are

\[
             O_S=-O_T,\qquad O_E=O_T,\qquad O_B=-O_T,
             \qquad O_T\ne0.                                  \tag{6}
\]

The alternating color tensor and the Grassmann exchanges make the
three spinor slots symmetric. The symmetric matrices `C Gamma` span
the four vector and six two-form Clifford matrices. Under the group
(1) they split into a temporal vector, spatial vector, electric
two-form and magnetic two-form. They are inequivalent, irreducible
real coordinate representations; each appears once in the Clifford
endomorphisms. This gives precisely the four contractions (5) before
symmetrizing the third spinor slot. The symmetrized tensors in (5)
have rank one. For example their tensor entries for any output spinor
position and three unordered input positions are obtained from

\[
 (C\Gamma)_{ab}\Gamma_{dc}
 +(C\Gamma)_{ac}\Gamma_{db}
 +(C\Gamma)_{bc}\Gamma_{da}.                             \tag{7}
\]

The certificate checks all `4 binomial(6,3)=80` entries, gives rank
one, and verifies the three relations (6) exactly. This proves that
one, not zero, cubic-gluino channel survives the actual thermal
symmetry. The full Lorentz-summed vector contraction vanishes because
`O_T+O_S=0`; its temporal and spatial parts do not vanish separately.

## 5. Divergences, Bianchi identities and equations of motion

This section separates the standard **local continuum-jet quotient**
used to organize mixing. Its relations are not imposed on clover
curvature or finite differences in the actual cutoff Ward identity.
The latter retains their explicit defects in `current_and_ward.md`.

For every row `r=1,...,6`, `Ar+Br` is a total derivative. The complete
six derivatives are, in the order of the table,

\[
\begin{aligned}
 &\partial_0\sum_i\gamma^i\operatorname{tr}(F_{0i}\lambda),\\
 &\sum_i\partial_i\gamma^0\operatorname{tr}(F_{i0}\lambda),\\
 &\sum_{i,j}\partial_i\gamma^j\operatorname{tr}(F_{ij}\lambda),\\
 &\partial_0\sum_{i<j}\gamma^{0ij}\operatorname{tr}(F_{ij}\lambda),\\
 &\sum_{i<j}\gamma^{0ij}
       [\partial_i\operatorname{tr}(F_{0j}\lambda)
        -\partial_j\operatorname{tr}(F_{0i}\lambda)],\\
 &\gamma^{123}[\partial_1\operatorname{tr}(F_{23}\lambda)
       +\partial_2\operatorname{tr}(F_{31}\lambda)
       +\partial_3\operatorname{tr}(F_{12}\lambda)].
\end{aligned}                                                   \tag{8}
\]

The two independent Bianchi relations are

\[
                        A4-A5=0,\qquad A6=0.                  \tag{9}
\]

The two full gluino-equation contractions satisfy

\[
\begin{aligned}
 \sum_i\gamma^{0i}\operatorname{tr}(F_{0i}\not\nabla\lambda)
     &=-B1-B2-B5,\\
 \sum_{i<j}\gamma^{ij}\operatorname{tr}(F_{ij}\not\nabla\lambda)
     &=B4-B3+B6.
\end{aligned}                                                   \tag{10}
\]

At zero mass, setting the gluino variational derivative to zero and
then using (8) and (9) gives

\[
                       A1+A2+A4=0,\qquad A3-A4=0.              \tag{11}
\]

At nonzero mass the left sides of (10) equal minus the corresponding
mass descendants of (2); the two descendants must be retained.

With `tr(T_a T_b)=-delta_ab/2`, the canonically normalized continuum
action is `||F||^2/(2g^2)+lambda^T C notnabla lambda/2`. Its gauge
variational equation reads

\[
 (\nabla^\mu F_{\mu\nu})^a
       =-\frac{g^2}{2}\epsilon_{abc}
                        \lambda^{bT}C\gamma_\nu\lambda^c.
                                                               \tag{12}
\]

Consequently its temporal and spatial contractions are separately

\[
                A2=\frac{g^2}{4}O_T,\qquad
                A1+A3=-\frac{g^2}{4}O_T.                      \tag{13}
\]

Their sum is already a consequence of (11). Starting from the twelve
derivative operators and one cubic operator, the two Bianchi
relations, six divergences, two gluino-equation relations and one
independent remaining gauge-equation relation leave dimension two.
One may use `A3` and `O_T` as representatives. This rank calculation
is also checked exactly by the certificate. All thirteen original
operators remain in the finite-cutoff problem; the quotient only
organizes which counterterms or current redefinitions can absorb
which local terms.

## 6. Completion statement and exclusions

The list is two dimension-7/2 operators, twelve dimension-9/2
derivative operators, one dimension-9/2 cubic operator, and the two
mass descendants when the scalar mass is nonzero. It contains the
full electric/spatial distinctions allowed by the actual thermal
group. Equations (8), (9), (10), (12) and (13) explicitly distinguish
divergences, Bianchi identities and variational equations.

The two residual classes are possible local obstructions after these
elementary redefinitions. They are **not** proved nonzero anomalies,
and neither is silently removed. No interacting critical mass,
renormalized supercurrent, restored rotation symmetry, supersymmetry
consistency condition or supercharge algebra is proved by E01.
The lower-dimensional Wilson mass breaking and the thermal seam are
present in the finite-cutoff identities that follow.
