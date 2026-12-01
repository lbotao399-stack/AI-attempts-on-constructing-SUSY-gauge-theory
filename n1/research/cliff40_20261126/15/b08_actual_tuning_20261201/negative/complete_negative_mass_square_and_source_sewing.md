# Complete negative-mass Wilson square and original source sewing

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Calculation: ChatGPT, GPT-6 Astra Pro, `/root/endpoint_structure`.
Research input: `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`, PR239.
Issue149, original Wilson--Majorana B08.3.

This calculation isolates the complete curvature error in a negative-mass
comparison with a positive mass. It gives an unconditional form inequality
on the entire original field space and its exact polynomial source sewing.
It does not establish the negative numerator sign, a negative-mass frequency
limit, or an admissible residual sequence. The physical current denominator
and both independently integrated factors in the Ward numerator remain the
original ones.

## 1. Original shifts and the reciprocal positive mass

The original unitary shifts include every adjoint link and the antiperiodic
temporal seam. Use the complete central derivative and Wilson terms

\[
\nabla_\mu^c=\frac{T_\mu-T_\mu^\dagger}{2},\qquad
L_\mu=\frac{2I-T_\mu-T_\mu^\dagger}{2}
       =\frac{(T_\mu-I)^\dagger(T_\mu-I)}2,
\]
\[
D_W(m)=mI+\sum_{\mu=0}^3L_\mu
              +\sum_{\mu=0}^3\gamma_\mu\nabla_\mu^c.
\tag{1}
\]

The shifts commute with every spin matrix, but shifts in different
directions need not commute. In particular, the anticommutator of two
nonnegative Wilson terms is not assumed nonnegative.

For every real \(-1<m<0\), direct expansion of the same full matrix gives

\[
\boxed{\begin{aligned}
D_W(m)^\dagger D_W(m)
={}&(1+m)^2
 D_W\!\left(-\frac{m}{1+m}\right)^\dagger
 D_W\!\left(-\frac{m}{1+m}\right)\\
&-m(m+2)\,[D_W(-1)^\dagger D_W(-1)-I].
\end{aligned}}
\tag{2}
\]

Indeed, both sides are expanded about the identical matrix \(D_W(-1)\).
The coefficient of its Hermitian part is \(1+m\) on both sides,
the coefficient of its squared norm is one, and the scalar term is
\((1+m)^2I\). No change of gauge law or fermionic variables is made.
At the original lower mass,

\[
m=-\frac1{2592},\qquad
-\frac{m}{1+m}=\frac1{2591},\qquad
-m(m+2)=\frac{5183}{6718464}.
\tag{3}
\]

The positive comparison mass is an auxiliary argument in the exact matrix
identity. It does not replace the mass in the original physical prescription.
It is strictly outside the original cap, since \(1/2591>1/2592\).
A positive-mass theorem restricted to that cap cannot be imported at this
auxiliary mass without checking its separate domain.

## 2. Every term of the complete Wilson square

Unitarity gives \(L_\mu^2-(\nabla_\mu^c)^2=2L_\mu\) and
\([L_\mu,\nabla_\mu^c]=0\). The following complete Wilson-square
identity is inherited from equation (11) of the earlier
[negative-mass admissibility theorem][negative-gap]; it is displayed
again to fix every term used in the weighted estimate:

\[
\begin{aligned}
D_W(-1)^\dagger D_W(-1)-I
={}&\sum_{\mu<\nu}\{L_\mu,L_\nu\}
-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu
 [\nabla_\mu^c,\nabla_\nu^c]\\
&+\sum_{\mu<\nu}\bigl(
 \gamma_\nu[L_\mu,\nabla_\nu^c]
 +\gamma_\mu[L_\nu,\nabla_\mu^c]\bigr).
\end{aligned}
\tag{4}
\]

Here \(\{A,B\}=AB+BA\) and \([A,B]=AB-BA\) are the ordinary
complete operator anticommutator and commutator. All six planes occur.

The exact symmetric positive completion of each Wilson anticommutator is

\[
\begin{aligned}
\{L_\mu,L_\nu\}
={}&\frac12\bigl[
 (T_\mu-I)^\dagger L_\nu(T_\mu-I)
 +(T_\nu-I)^\dagger L_\mu(T_\nu-I)\bigr]\\
&+\frac14\bigl[
 (T_\mu-I)^\dagger[T_\mu,L_\nu]
 +[L_\nu,T_\mu^\dagger](T_\mu-I)\\
&\hspace{19mm}
 +(T_\nu-I)^\dagger[T_\nu,L_\mu]
 +[L_\mu,T_\nu^\dagger](T_\nu-I)\bigr].
\end{aligned}
\tag{5}
\]

The first line is nonnegative. The following two lines are retained
exactly. Each displayed adjoint pair has a real quadratic form.
For \(\epsilon,\eta\in\{-1,1\}\), an exponent \(-1\) on a shift means
its full inverse, including its seam sign. The complete Clifford terms
in (4) are exactly

\[
\begin{aligned}
&-\gamma_\mu\gamma_\nu[\nabla_\mu^c,\nabla_\nu^c]
 +\gamma_\nu[L_\mu,\nabla_\nu^c]
 +\gamma_\mu[L_\nu,\nabla_\mu^c]\\
&\quad=\frac14\sum_{\epsilon,\eta=\pm1}
 (\epsilon\gamma_\mu-\eta\gamma_\nu
       -\epsilon\eta\gamma_\mu\gamma_\nu)
 [T_\mu^\epsilon,T_\nu^\eta].
\end{aligned}
\tag{6}
\]

Thus every error term is an actual oriented plaquette commutator.
For example,

\[
[T_\mu^\epsilon,T_\nu^\eta]
=\bigl(T_\mu^\epsilon T_\nu^\eta
        T_\mu^{-\epsilon}T_\nu^{-\eta}-I\bigr)
       T_\nu^\eta T_\mu^\epsilon.
\tag{7}
\]

Equation (7) includes all four orientations in every plane; a small
averaged clover is not substituted for the individual commutators.

## 3. An unconditional full-field negative-mass inequality

For every pair of distinct directions and both signs, the complete
four-spinor matrix has exact norm

\[
\left\|\epsilon\gamma_\mu-\eta\gamma_\nu
       -\epsilon\eta\gamma_\mu\gamma_\nu\right\|
=1+\sqrt2.
\tag{8}
\]

Its adjoint square is
\(3I-2(\epsilon\gamma_\mu+\eta\gamma_\nu)\), and the square of
the expression in parentheses is \(2I\). These are identities of
the full four-spinor matrices.

On a complete complex test spinor, Cauchy bounds the sum of all terms
in (6) by \((1+\sqrt2)\sqrt6/2\) times its norm times the square
root of the sum of the squared norms of all 24 commutators acting on
that same spinor. The adjoint-pair error in (5) has coefficients
\(1,1/2,1/2,0\) on those four commutator norms, using
\(\|T_\mu-I\|\le2\). Over all six planes its corresponding
constant is

\[
\sqrt{6(1+1/4+1/4)}=3,
\qquad
3+\frac{(1+\sqrt2)\sqrt6}{2}<6.
\tag{9}
\]

The last inequality follows from \(\sqrt2<3/2\), since
\(9/2+3\sqrt2<9\). The estimate also holds for an arbitrary matrix
of full test columns with the Hilbert--Schmidt norm: sum the column
forms and apply Cauchy once more. In particular its constant is
independent of the number or cutoff dependence of source coefficients.

Substitute (4)--(6) into (2), retaining the positive identity

\[
\begin{aligned}
&(1+m)^2
 D_W\!\left(-\frac{m}{1+m}\right)^\dagger
 D_W\!\left(-\frac{m}{1+m}\right)\\
&\quad=m^2I-2m(1+m)\sum_\mu L_\mu
 +(1+m)^2D_W(0)^\dagger D_W(0).
\end{aligned}
\tag{10}
\]

Apply the scalar inequality \(2ab\le a^2+b^2\) to the complete
curvature-error form with the norm-square coefficient \(m^2/2\).
Equations (8)--(10) give the full operator inequality

\[
\boxed{\begin{aligned}
&D_W(m)^\dagger D_W(m)
 +18(m+2)^2\sum_{\mu<\nu}\sum_{\epsilon,\eta=\pm1}
 [T_\mu^\epsilon,T_\nu^\eta]^\dagger
 [T_\mu^\epsilon,T_\nu^\eta]\\
&\quad\ge\frac{m^2}{2}I
 -2m(1+m)\sum_\mu L_\mu
 +(1+m)^2D_W(0)^\dagger D_W(0)\\
&\qquad\quad
 -\frac{m(m+2)}2\sum_{\mu<\nu}\bigl[
 (T_\mu-I)^\dagger L_\nu(T_\mu-I)
 +(T_\nu-I)^\dagger L_\mu(T_\nu-I)\bigr].
\end{aligned}}
\tag{11}
\]

Every term on the right is nonnegative when \(-1<m<0\). In particular
the curvature penalty and norm lower bound at the original lower cap are

\[
18(m+2)^2=\frac{26863489}{373248},\qquad
\frac{m^2}{2}=\frac1{13436928}.
\tag{12}
\]

No small-field restriction is used in (11). The curvature penalty is a
term in a proved inequality, not a change in the physical action.
It may not be dropped on the original compact integration domain.

## 4. Exact sewing to every original source column

Use the original complete source-row matrix \(F(U)\): the original
source column is \(F(U)\lambda\), with its original four output spinor
positions. The following pointwise matrix is the complete original
two-gluino polynomial, before gauge integration:

\[
\int d_C\lambda\,e^{-S_f(m)}
       \lambda\,[F(U)\lambda]^T.
\]

The Grassmann equation of motion gives exactly

\[
\boxed{\begin{aligned}
D_W(m)\int d_C\lambda\,e^{-S_f(m)}
       \lambda\,[F(U)\lambda]^T
=\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
       C^{-1}F(U)^T.
\end{aligned}}
\tag{13}
\]

Both sides of (13) are polynomials. It therefore holds on every
singular background as well as on the invertible ones. On an invertible
background the integral is the Pfaffian ratio times
\(D_W(m)^{-1}C^{-1}F(U)^T\); that formula is not its definition at a kernel.

Apply (11) to every column of the entire integral in (13), sum the
quadratic forms, and retain or bound its explicitly nonnegative terms.
Unitarity of the original charge matrix gives the exact consequence

\[
\begin{aligned}
&\frac{m^2}{2}
 \left\|\int d_C\lambda\,e^{-S_f(m)}
       \lambda\,[F(U)\lambda]^T\right\|_{\rm HS}^2\\
&\quad\le
 \left|\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}\right|^2
 \|F(U)\|_{\rm HS}^2\\
&\qquad+18(m+2)^2\sum_{\mu<\nu}\sum_{\epsilon,\eta=\pm1}
 \left\|[T_\mu^\epsilon,T_\nu^\eta]
 \int d_C\lambda\,e^{-S_f(m)}
       \lambda\,[F(U)\lambda]^T\right\|_{\rm HS}^2.
\end{aligned}
\tag{14}
\]

All spacetime rows, color inputs, and four spinor outputs occur in (13)
and (14). The same result holds for the complete stacked electric and
magnetic rows and arbitrary cutoff-dependent complex combinations.
Nothing requires inversion of a source Gram matrix.
These statements concern the original linear source columns and their
two-gluino polynomial cofactors. They do not, by themselves, bound the
cubic Ward insertion or its four- and six-gluino source minors.

## 5. What is needed to extend the physical frequency argument

Equation (14) is a polynomial sewing identity and estimate, but its
positive quantities contain squares of the complete Pfaffian cofactors.
The vacuum factor in its first term is the squared Pfaffian. Integrating
(14) with the original gauge weight is legitimate; it does not turn that
square into the original one-Pfaffian current density or into the original
current normalization \(N^3Z_Nc_2(t)\).

The physical Ward numerator remains

\[
P_N=\widehat s_2\widehat\tau_1-
      \widehat s_1\widehat\tau_2,
\tag{15}
\]

where each factor is its own complete gauge and Majorana integral.
The square in (14) is not either product in (15). A source-sewn physical
comparison must control the curvature terms in the actual reflection
density and retain its original normalization. A bound on plaquettes in
the vacuum density, or in a different positive source density, does not
perform that step.

The inherited positive-frequency argument also uses a configurationwise
positive-mass inverse bound, the nonnegative original Pfaffian measure,
and a fixed-gap physical source limit. Equation (11) supplies no such
negative-mass assertions by itself. The older complete reflected-source
majorant already controls the negative unnormalized source polynomial;
its extensive partition-ratio factor remains an independent obstacle at
fixed negative mass. That inherited result is not counted again here.

## 6. Exact independent-history polarization

The squared-Pfaffian issue above is specific to applying (11) pointwise
to a whole-history cofactor. It does not exclude an independent-history
argument. For any two complete gauge histories \(U,V\), including all
their separate original link variables, the exact identity is

\[
\begin{aligned}
D_W(m;U)^\dagger D_W(m;V)
={}&(1+m)^2
 D_W\!\left(-\frac m{1+m};U\right)^\dagger
 D_W\!\left(-\frac m{1+m};V\right)\\
&-m(m+2)\,[D_W(-1;U)^\dagger D_W(-1;V)-I].
\end{aligned}
\tag{16}
\]

This follows by expanding both matrices about \(D_W(-1)\); the
coefficient of each ordered cross term is unchanged. It is valid for
independent fields, with no equality between their links. However,
the Hermitian part of the last bracket is exactly

\[
\begin{aligned}
&\frac12\bigl[D_W(-1;U)^\dagger D_W(-1;V)
              +D_W(-1;V)^\dagger D_W(-1;U)\bigr]-I\\
&=\frac12\bigl[D_W(-1;U)^\dagger D_W(-1;U)-I
              +D_W(-1;V)^\dagger D_W(-1;V)-I\bigr]\\
&\quad-\frac12\bigl[D_W(-1;U)-D_W(-1;V)\bigr]^\dagger
                    \bigl[D_W(-1;U)-D_W(-1;V)\bigr].
\end{aligned}
\tag{17}
\]

The last term is nonpositive and compares two independent histories.
It is not bounded by the within-history plaquette commutators in (11).
Before taking a Hermitian part, the antisymmetric ordered cross term
also remains. After sandwiching (16) by the two original full cofactor
columns and integrating independently, each term is the corresponding
inner product of integrated columns. Equation (16) is still an exact
identity, but (11) does not give a positive lower bound for its mixed
bracket. Omitting the last term of (17) would introduce precisely the
missing assertion.

The physical correlators also contain their complete sink clover and
current rows. Those link-dependent rows must remain inside each of the
two integrations. They cannot be pulled through \(D_W\): the resulting
ordered commutators contain the full transported clover difference
and its Clifford commutator. An unmarked charged vector has zero gauge
average and is not a replacement for this gauge-invariant source/sink
sewing. Equations (16)--(17) therefore provide a valid two-history
reduction, not the orientation of the original numerator in (15).

## 7. What changes on an actual open time cylinder

A half-cylinder may be used only with its complete boundary data.
Deleting the seam from the original temporal shift makes \(T_0\) a
partial isometry; the spatial shifts remain unitary. Direct matrix
multiplication, before any gauge integration, gives

\[
\begin{aligned}
L_0&=\frac12(T_0-I)^\dagger(T_0-I)
       +\frac12(I-T_0^\dagger T_0),\\
L_0^2-(\nabla_0^c)^2
 &=2L_0-I+\frac12(T_0T_0^\dagger+T_0^\dagger T_0),\\
[L_0,\nabla_0^c]&=\frac12(T_0T_0^\dagger-T_0^\dagger T_0).
\end{aligned}
\tag{18}
\]

The original paired temporal hopping matrix is
\(\frac12[(I-\gamma_0)T_0+(I+\gamma_0)T_0^\dagger]\).
Its adjoint square minus the identity is

\[
-\frac12\bigl[(I+\gamma_0)(I-T_0T_0^\dagger)
              +(I-\gamma_0)(I-T_0^\dagger T_0)\bigr].
\tag{19}
\]

This nonpositive boundary multiplication term must be added to the
right side of (4) on the open cylinder. Furthermore, for each spatial
\(\nu\), equation (5) for \(\{L_0,L_\nu\}\) gains the nonnegative
term

\[
\frac12(I-T_0^\dagger T_0)L_\nu.
\tag{20}
\]

The two factors in (20) commute because a spatial hop preserves the
temporal boundary. Equations (18)--(20) include every boundary spinor
position. In (6) a negative orientation now means the adjoint, which
is no longer an inverse for \(T_0\); the closed-loop factorization
(7) cannot be used across the removed seam. The open version of (11)
therefore has the additional nonnegative left-hand term

\[
\frac{-m(m+2)}2\bigl[(I+\gamma_0)(I-T_0T_0^\dagger)
                    +(I-\gamma_0)(I-T_0^\dagger T_0)\bigr],
\tag{21}
\]

and the additional nonnegative right-hand term
\(-m(m+2)\sum_{\nu=1}^3(I-T_0^\dagger T_0)L_\nu/2\).
Dropping (21) is not a legitimate boundary-free negative-mass estimate.

These are exact statements about the complete open matrix. They are
not yet a Grassmann sewing theorem for its coherent boundary kernel.
An actual half amplitude retains the boundary fermionic variables and
the hopping couplings across the cut. Its Grassmann equation of motion
therefore contains the boundary coupling multiplying the full
boundary/source kernel, in addition to the interior source contact.
Neither contact is represented by the whole-cylinder cofactor in (13).
No coherent-boundary contact formula is asserted here without fixing
the original ordered boundary convention.

The physical reflection form pairs gauge-integrated half amplitudes.
Its square is an integral over two independent half histories. A
pointwise quadratic form for a gauge-dependent \(D_W(U)\), integrated
on the diagonal \(U=V\), does not automatically bound that off-diagonal
form. A successful passage must construct the full ordered boundary
kernel, control (19)--(21) and its source contacts, and establish the
required comparison after the independent integrations. This is the
precise missing physical sewing step; it is not an impossibility claim.

The additional calculation supplies the reciprocal-mass identity,
the unconditional commutator-square estimate (11), the full linear-
source cofactor sewing, and the retained independent-history and
boundary defects. The inherited complete Wilson-square expansion
and its admissibility method receive no new credit. No endpoint or
score is asserted.

## Sources and finite verification

The Wilson matrix, source rows, charge orientation, and full clovers are
the original [current and Ward formulas][ward]. The earlier exact axial
and staggered reflection calculations, including their retained Wilson
insertions and changed source momentum, are [the reflection audit][reflection].
The full reflected-source bound and its normalization boundary are
[the kinetic-source comparison][source-comparison].

The earlier [negative-mass admissibility theorem][negative-gap],
blob `6a2012ae93f30c1b2f22b557c3d12ce74d29c320`, already proves
the complete identity (4), a noncommuting positive-completion method,
and \(\|D_W(-1/2592)^{-1}\|\le4320\) when every original
plaquette obeys \(\|I-U_p\|\le1/311040\). Its completion averages
the two opposite orientations of one direction; (5) instead averages
the two directions before retaining the actual commutator columns.
The distinction in (11) is an unconditional quadratic-form penalty
on those columns, with no global smoothness hypothesis. It does not
improve or reaward the inherited smooth-field inverse theorem, and
does not resolve its signed physical-normalization or orientation gap.

The companion verifier checks the complete squared identities, all
24 oriented commutators, the independent-history polarization and
the open-cylinder boundary terms on the inherited 192-coordinate
noncommuting rational-link thermal lattice. A separate complete
twelve-coordinate Majorana algebra checks the entire mass-polynomial
cofactor identity with all four original source outputs. These finite
checks do not evaluate the physical gauge integral or replace the
all-lattice proof.

[ward]: ../../b08_bv_exact_center_20261129/haar/inputs/current_and_ward.md
[reflection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/38a2fa6955acf2749efdc01bd12a8e0d4ea0123f/n1/research/cliff40_20261126/15/b08_bv_anchor_20261130/reflection/complete_mass_reflection_anchor_audit.md
[source-comparison]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/38a2fa6955acf2749efdc01bd12a8e0d4ea0123f/n1/research/cliff40_20261126/15/b08_kinetic_source_control/signed_source/full_kinetic_comparison.md
[negative-gap]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/38a2fa6955acf2749efdc01bd12a8e0d4ea0123f/n1/research/cliff40_20261126/15/b08_integrated_certificates_20261128/ward_mass/negative_mass_complete_gap.md
