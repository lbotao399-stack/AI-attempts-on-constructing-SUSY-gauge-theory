# The actual first-output scalar compensation moves the next mean

**25 November 2026 UTC. Human operator: Li Botao. AI author: GPT-6 Astra
Pro, scalar-energy agent. Parent Issue 72; Wilson–Majorana, bounded C15
calculation. Canonical input:
8316bf4e302d1e3c734f433907e174c983628666. Independently read physical
axis input: PR 71 at ff9f764c10e2c1f52717f777ba68581081936e0e.**

The canonical positive reference and the actual first classical output
have identical full flat Hessians. This calculation identifies their
first unequal force in the next integration, and computes the entire
cubic response of its scalar profile. It is a test of the full
physical variational action, with the full-link identification supplied
by the pinned PR71 proof. It does not define a smaller physical model.

## 1. Exact physical and reference quartics

Use the one-axis terminal field of the pinned
[full-coordinate proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff9f764c10e2c1f52717f777ba68581081936e0e/n1/research/c15_axis_quartic_20261125/README.md):
\[
 U_2(X)=\exp(it\,y_{X_1}\sigma_3/2),\qquad
 U_\mu(X)=I\quad(\mu\ne2).
 \tag{1}
\]
Every incoming compact gauge variable is still minimized in the
definition of the physical classical action. The pinned
[nonlinear identification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff9f764c10e2c1f52717f777ba68581081936e0e/n1/research/c15_axis_quartic_20261125/nonlinear_axis_reduction.md)
retains the physical longitudinal holonomy and proves the full
stationary equations at each fixed finite depth and volume.

Let \(y\) now be a periodic six-entry incoming profile for the second
step. In the existing axial notation, \(F_X=y_{X+1}-y_X\),
\((Lw)_X=2w_X-w_{X-1}-w_{X+1}\), and
\[
                         K_1=(I+23L/27)^{-1}.
 \tag{2}
\]
All quantities in this note are divided by the number of terminal
transverse sites. At the incoming level there are 27 transverse sites
per terminal transverse site.

The exact first-output physical quartic is
\[
 \sum_{X=0}^{5}P_1((K_1F)_{X-1},(K_1F)_X),
 \tag{3}
\]
where the pinned full calculation gives
\[
 P_1(p,w)=
 \frac{-44177(p^4+w^4)+158024(p^3w+pw^3)-228180p^2w^2}
      {3779136}.
 \tag{4}
\]
The canonical positive reference on the same physical fields is exactly
\[
 2\sum_X\sin(tF_X/2)(K_1\sin(tF/2))_X
                      +2\sum_X(1-\cos(tF_X/2))^2 .
 \tag{5}
\]
Its complete quartic is therefore
\[
              -\frac1{24}\sum_X F_X^3(K_1F)_X
                              +\frac1{32}\sum_XF_X^4 .
 \tag{6}
\]
The scalar compensation is the reference minus the physical action,
with the positive sign specified in the exact density identity. Its
quartic polynomial in the second integration is exactly 27 times
(6) minus 27 times (3).

The replay independently verifies (3) without reusing its filtered
formula. It solves the original 18-entry first-step quadratic history
for arbitrary six-entry \(y\). It then evaluates every finest Wilson
quartic and the original kernel quartic
\[
 -\frac{m_1m_3}{24}
       +\frac{m_1^2m_2}{16}-\frac{m_1^4}{32},
 \qquad
 m_k=\frac13\sum_{r=0}^{2}
               (3y_0(3X+r)-y(X))^k .
 \tag{7}
\]
Each of the three displayed angles occurs with multiplicity 27 among
the actual 81 ordered paths. Equality with (3) is an exact polynomial
identity in all six independent entries.

The same axial stationary calculation is valid for the full canonical
reference. At these Cartan fields every transport commutes with the
curvature matrix. A non-Cartan first variation has zero trace against
the Cartan background. A Cartan variation of a direction-one link
in the gauge action gives the transverse difference of a slice-constant
curvature derivative, whose translated sum is zero; the other
non-profile link directions vanish in the same way. Its direction-two
derivative is exactly the derivative of (5). For the kernels, the full
longitudinal polar matching of the pinned nonlinear proof applies to
any axial profiles and gives zero classical cost in the other outgoing
directions. The direction-two connector forces cancel between
neighboring transverse coarse roots, leaving exactly the three-angle
formula (7). The longitudinal holonomy remains available and is not
set to a periodic gauge difference. These facts verify stationarity
against every original fine-link direction. The full positive
flat Hessian and local stationary uniqueness then identify the
profile solution with the canonical stationary branch near zero.

## 2. The common full linear profile

For the final two-entry profile \((1,-1)\), the complete second-step
quadratic action is
\[
 \frac{27}{2}\sum_X F_X(K_1F)_X
 \,+\frac12\left(y_0+y_1+y_2-t\right)^2
 \,+\frac12\left(y_3+y_4+y_5+t\right)^2 .
 \tag{8}
\]
The positive Hessian of (8) is exactly the six-by-six matrix
recorded in the certificate. Its six leading principal minors are
strictly positive rational numbers, also recorded there.
Solving all six stationary equations gives
\[
 [t]y_1=
        \frac1{3489}(173,227,173,-173,-227,-173).
 \tag{9}
\]
Here \(y_1\) is the entire incoming profile at level one, as in the
physical history notation. It is not one scalar coordinate.

The identity (9) is shared by the actual physical history and the
canonical reference history because their complete quadratic actions
agree. For a directly checkable two-variable display of (8), substitute
\((y_0,y_1,y_0,-y_0,-y_1,-y_0)\) only in this calculation:
\[
 \frac{138017}{2975}y_0^2
       -\frac{27466}{2975}y_0y_1
       +\frac{56192}{2975}y_1^2
                         -4ty_0-2ty_1+t^2.
 \tag{10}
\]
The full six-coordinate equations, rather than this displayed
symmetry substitution alone, are what the replay solves.

One may repeat the terminal pattern three times to obtain period six,
and repeat the incoming pattern to period eighteen. With transverse
terminal periods divisible by three, this gives a torus compatible
with another blocking step. The formulas per repeated period are
unchanged. No small-period identification is used to remove a field.

## 3. The nonzero actual cubic force and quadratic energy coefficient

Differentiate the complete six-variable quartic compensation from
Section 1, then evaluate it at (9). The exact cubic force coefficient is
\[
 \boxed{\displaystyle
 \frac1{4679787297325}
 (6636088642,-1007417916,6636088642,
                    -6636088642,1007417916,-6636088642).}
 \tag{11}
\]
This is the derivative of the action per terminal transverse site.
It is not mislabeled as a single-link derivative: a coherent profile
variation moves 27 incoming links per terminal transverse site.
On the translation-invariant configuration the corresponding force
at any individual incoming link is the appropriate entry of (11)
divided by 27.

The compensation value at (9) is
\[
                         \frac{347462656}{5488328699283}.
 \tag{12}
\]
Its full six-by-six second derivative at that point is in the
certificate. In particular its first diagonal entry is
\[
                \frac{1230195158329311}{24516773899520000}>0.
 \tag{13}
\]
Thus the fine quadratic energy envelope also contains a genuine term
of order \(t^2\) at the nonflat mean. The matrix identity
\[
 \bigl(\hbox{full compensation Hessian at (9)}\bigr)[t]y_1
             =3\,\bigl(\hbox{force in (11)}\bigr)
 \tag{14}
\]
is verified entry by entry and follows independently from homogeneity
of the quartic polynomial.

Because the complete derivative in (11) is nonzero, merely subtracting
the compensation's value at the canonical mean cannot give an
envelope of the form
\(\lambda\sum_e|v_e|^2\) for every sufficiently small \(v\), with
finite \(\lambda\). Differentiating such an envelope at \(v=0\)
would force every first derivative to vanish.
The full linear term must remain, or the actual mean must move.

## 4. Exact cubic difference of the two means

The outgoing kernel quartic is identical in the physical and reference
calculations. It cancels in the difference of their cubic stationary
equations. Let \(H\) be the exact Hessian of (8), retaining the
source's full positive quadratic form. The reference cubic mean minus
the physical cubic mean is consequently minus \(H^{-1}\) times (11):
\[
 \boxed{\displaystyle
 [t^3]\bigl(y_{1,\mathrm{reference}}-y_{1,\mathrm{physical}}\bigr)
  =\frac1{4000991621777307}
  (-246035400236,-14529751976,-246035400236,
                  246035400236,14529751976,246035400236).}
 \tag{15}
\]
Every entry is nonzero. Calling both means the same stationary map
after matching the free Hessian would lose this exact coefficient.

The quadratic cost of the force displacement is
\[
 \frac12\,(\hbox{force in (11)})^T
          H^{-1}(\hbox{force in (11)})
 =\frac{3250787917616428637008}
        {18723789768297192138546803775}>0.
 \tag{16}
\]
It is a sixth-degree background coefficient. On a moving background
of size \(t=r_cg^{3/4}\), its exact contribution divided by \(g^2\)
has power \(g^{5/2}\). This is compatible with a strict-reserve
linear treatment; it is not a proof of a global compact bound.

The replay verifies the physical side of (15) a second way. It solves
the simultaneous quadratic history matrix for all 24 original scalar
profile entries at levels zero and one, and then solves all 24 cubic
stationary equations using the original Wilson and kernel quartics.
Its six middle-level cubic entries agree exactly with the independently
eliminated physical calculation. The longitudinal cubic shifts are
retained through the pinned full nonlinear reduction; their exact
zero-cost polar matching is not replaced by periodic pure-gauge shifts.

## 5. Scope, source information, and finite width

The above rational coefficients are coefficients of the actual
zero-width classical scalar action. The complete normalized finite-width
kernel correction has not been discarded. Section 3 of
[actual_scalar_force_and_energy.md](actual_scalar_force_and_energy.md)
keeps it exactly and bounds its divided-by-\(g^2\) rooted coefficient
norm by 40. The same note supplies an actual, uniform flat-tube
bound for the complete linear exponential, including its odd orders,
and an intermediate-field coefficient-energy bound.

The scalar coefficient tested here is one coefficient of the complete
source functional. Every Majorana field and original source remains
in that functional and in the exact density identity. This test proves
a necessary scalar distinction; it makes no sufficiency claim about
the other twenty curvature channels, other backgrounds, source
normalization, or the mass trajectory.

Command actually run:

    python3 -I -B n1/research/stage45_20261124/energy_continuation/scalar/verify_actual_second_step_force.py

The run used SymPy 1.14.0 and passed the independent 18-coordinate
quartic identity, all 24 linear and cubic physical history equations,
the complete six-variable force and Hessian, and the exact mean
displacement. Its output is
[actual_second_step_force_certificate.json](actual_second_step_force_certificate.json).
The certificate is finite; uniform claims belong only to the separately
stated analytic estimates in the companion note. The frozen score is 40.
