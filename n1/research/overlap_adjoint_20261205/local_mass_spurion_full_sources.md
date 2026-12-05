# Local mass sources with the complete overlap contact law

Issue #305; route `adjoint_overlap`; suppliers for B08.5 and C15. Human
operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro, `/root`. Input main:
`5a620493a0e5f4989ec6ce00855f7a285c111afc`. The original thermal spin
structure, all four spinor components, three adjoint colours, Haar weight,
and plus-exponent Berezin orientation are retained. No scoring change is
claimed. This extends the constant-mass calculation in
[the current-basis audit](e01_symmetry_audit.md) to independent local mass
sources and gives their exact contacts and a common first-block domain.

## 1. The local source and its exact physical representative

Use the existing variables `D`, `C`, `lambda`, `chi`, `psi=lambda+chi`,
and the odd source column `eta` from
[the onsite axial source identity](onsite_axial_sources.md). In this note
`chi` is that auxiliary field, not an additional physical gluino. Its
ultralocal Gaussian is divided by `Pf(-C)`. Allow the existing mass `m`
to be a multiplication operator by a scalar `m(x)` at every fine site;
it acts as the identity in spin and colour. The square root below is
the analytic branch equal to one at `m=0` and is used only for
`sup_x |m(x)|<1`.

The exact identity, with no inverse of the physical massless operator, is

\[
\begin{aligned}
&\frac{1}{\operatorname{Pf}(-C)}
 \int d\lambda\,d\chi\;
 \exp\!\left[
 \frac12\lambda^TCD\lambda-\frac12\chi^TC\chi
 +\frac12(\lambda+\chi)^TCm(\lambda+\chi)
 +\eta^T(\lambda+\chi)\right]\\
&\quad=
 \exp\!\left[-\frac12\eta^TC^{-1}(1-m)^{-1}\eta\right]
 \int d\lambda\;
 \exp\!\left[
 \frac12\lambda^TC\bigl(m+(1-m)^{1/2}D(1-m)^{1/2}\bigr)\lambda
 +\eta^T(1-m)^{-1/2}\lambda\right].                 \tag{1}
\end{aligned}
\]

The order of the two factors beside `D` matters for a varying mass. For
the rest of this note `D_m` denotes precisely the matrix inside the
parentheses in (1). At constant mass it is exactly the original
`D_m=m+(1-m)D`. This defines a local-source extension of the same
physical constant-mass family; it replaces no constant-mass trajectory.

To prove (1), first perform the `chi` integral. Its quadratic matrix is
`-C(1-m)`. The remaining quadratic matrix, source row and contact are,
in order,

\[
 C\bigl(D+m(1-m)^{-1}\bigr),\qquad
 \eta^T(1-m)^{-1},\qquad
 -\frac12\eta^TC^{-1}(1-m)^{-1}\eta .               \tag{2}
\]

These follow from the exact Schur complement: the mixed quadratic
blocks are both `Cm`, while

\[
 C(D+m)-(Cm)[C(m-1)]^{-1}(Cm)
       =C\bigl(D+m(1-m)^{-1}\bigr).
\]

In the remaining integral change the fine variable by
`lambda_old=(1-m)^{1/2} lambda`. The prefactor and Berezin Jacobian cancel:

\[
\frac{\operatorname{Pf}[-C(1-m)]}{\operatorname{Pf}(-C)}
 \det(1-m)^{-1/2}=1.                              \tag{3}
\]

Indeed multiplication by `(1-m)^{1/2}` commutes with `C`, so Pfaffian
congruence gives the first ratio as `det(1-m)^{1/2}` on the same branch.
The transformed matrix and row are those in (1). The integration order
uses the original full-lattice orientation; the fine dimension `12V`
is even, so exchanging the two complete even-dimensional integration
blocks introduces no sign.

Every original source coefficient is recovered: replace `eta` on the
left of (1) by `(1-m)^{1/2} eta` and multiply by
`exp(eta^T C^{-1} eta/2)`. The right side is then exactly

\[
 \int d\lambda\;
       \exp\!\left[\frac12\lambda^TCD_m\lambda+\eta^T\lambda\right].
                                                               \tag{4}
\]

This retains every coinciding-source contact. Polynomial insertions and
gauge-dependent source rows are obtained by taking coefficients of (4).
No division by a pointwise vacuum Pfaffian occurs, including in sectors
where that Pfaffian vanishes. The left side of (1) is a finite polynomial
in all local masses. Thus the singular-looking factors on the right
have the exact cancellations required by that polynomial on their
domain of use; (1) never defines a separate integral at a singular
change of variables.

## 2. The complete local mass insertion, including source contacts

Let `Z_m(U,eta)` have its existing meaning: the original unnormalized
source integral (4), now with the local-source extension `D_m` just
specified. Differentiation with respect to one real scalar `m(x)` at
zero acts on its quadratic exponent as

\[
\left.\frac{\partial}{\partial m(x)}
       \frac12\lambda^TCD_m\lambda\right|_{m=0}
  =\frac12\lambda(x)^TC\bigl[(1-D)\lambda\bigr](x).              \tag{5}
\]

For the verification, differentiating each square root gives `-1/2`
at the marked site. The two resulting ordered bilinears coincide:
`D^T C=CD` and Grassmann reordering turn the term with the marked-site
factor on the right of `D` into the one with that factor on its left.
Their sum therefore gives exactly the `-D` term in (5). Summing (5)
over all sites gives the original scalar derivative
`lambda^T C(1-D)lambda/2`.

Before the next formula, the derivative with respect to the odd source
column is the column of left Grassmann derivatives on its original
spin-colour space. Differentiating the whole
right side of (1), not just its quadratic matrix, gives

\[
\begin{aligned}
&\left.\frac{\partial}{\partial m(x)}
 \left\{
 e^{-\eta^TC^{-1}(1-m)^{-1}\eta/2}
 Z_m\bigl(U,(1-m)^{-1/2}\eta\bigr)
 \right\}\right|_{m=0}\\
&\quad=e^{-\eta^TC^{-1}\eta/2}
 \left[
 \left.\frac{\partial Z_m(U,\eta)}{\partial m(x)}\right|_{m=0}
 +\frac12\eta(x)^T\frac{\partial Z_0(U,\eta)}{\partial\eta(x)}
 -\frac12\eta(x)^TC^{-1}\eta(x)Z_0(U,\eta)
 \right].                                                   \tag{6}
\end{aligned}
\]

The left side inserts the local operator `psi(x)^T C psi(x)/2`
in the doubled representation. Equation (6) explicitly gives its
physical mass insertion, source rescaling contact and pair contact.
Repeated derivatives of (1) are the full local mass-source hierarchy;
all contact terms are determined by the displayed finite polynomial.
Discarding either contact in (6) changes that hierarchy.

## 3. The local spurion law at every source degree

The massless doubled change of variables in
[onsite_axial_sources.md](onsite_axial_sources.md) takes
`psi` to `i chir psi` and has determinant `exp(i pi nu/2)`.
On the original untwisted collar `nu` is divisible by four by
[the all-collar index identification](cubical_index_action.md).
Since `m(x)` commutes with `chir`,

\[
 (i\,\mathrm{chir})^TCm(i\,\mathrm{chir})=-Cm.                 \tag{7}
\]

Consequently the left side of (1) at `(m,(i chir)^T eta)` equals the
same complete integral at `(-m,eta)`, at each admitted fine field.
The original gauge integration preserves this polynomial identity.
Each local mass derivative therefore changes the quarter-turn
character by a minus sign, with the complete contacts in (6) included.
This is an onsite local-source statement, with arbitrary independent
mass insertions and every induced source degree. Identifying it with
a uniformly local renormalized action still requires that action and
its physical normalization to be controlled.

## 4. One simultaneous local-mass tube for the physical first block

Use the unchanged physical width-three average `Q_3` and lift
`L_m=D_m+Q_3^*Q_3`. At zero local mass the reviewed
[all-collar estimate](donor334-first-lift-review.md) gives

\[
 \operatorname{Re}L_0\ge\frac1{156},\qquad
 \|L_0^{-1}\|\le156.                                        \tag{8}
\]

Allow arbitrary simultaneous complex masses satisfying
`sup_x |m(x)| <= 1/1248`. The scalar binomial series gives

\[
 \|(1-m)^{1/2}-1\|
 \le1-\sqrt{1-1/1248}\le\frac1{1248},\qquad
 \|(1-m)^{1/2}\|\le1+\frac1{1248}.
\]

Because `||D||<=1`, the ordered product in (1) satisfies

\[
\begin{aligned}
 \|D_m-D\|
 &\le \frac3{1248}+\frac1{1248^2}
  \le\frac4{1248}=\frac1{312},\\
 \|L_m^{-1}\|
 &\le\frac{156}{1-156/312}=312 .                            \tag{9}
\end{aligned}
\]

The perturbation estimate is in operator norm and has no factor
counting the perturbed sites. It supplies a single zero-free tube for
the lifted Pfaffian and the complete first Schur/source expressions.
It does not assert a zero-free tube for the original massless vacuum
at each gauge field. The transpose identity `D_m^T C=CD_m` holds
because the local mass factors commute with `C` and are symmetric.
For real `0<=m(x)<=1/1248`, also

\[
 \operatorname{Re}D_m
   =m+(1-m)^{1/2}D^*D(1-m)^{1/2}\ge0 .                       \tag{10}
\]

The real lifted Pfaffian stays strictly positive along multiplication
of all masses by a parameter from zero to one, using (9) and its
positive orientation at zero. The exact coarse density retains the
original factor `3^{-6V_c}`. Its constant coefficient is positive on
every coarse gauge fiber of positive gauge weight for this real
local-mass domain.

For clarity, the original operator itself is exponentially local
uniformly on this mass domain: for distinct sites, its kernel is
exactly `(1-m(x))^{1/2} D(x,y) (1-m(y))^{1/2}`. The added `m(x)` term
is onsite. Bounds for the lift and its marked derivatives can use (9)
inside the same convergent path expansion as
[first_lift_local_action.md](first_lift_local_action.md). A fixed
finite list of local mass derivatives has Cauchy price at most
`k! 2496^k` on the inner half tube, multiplying the unmarked supremum
bound; this estimate permits coinciding sites and retains all
spin-colour coordinates.

## 5. What is and is not supplied

Equations (1)--(10) give a local mass-source definition compatible with
the original constant-mass family, all physical source contacts, its
exact axial spurion law and a volume-independent first-lift domain
through zero mass. The all-field analytic argument is separate from
the finite algebra replay in
[check_local_mass_spurion.py](check_local_mass_spurion.py).

The original physical terminal numerator divided by `Z_0` remains
unbounded by this argument. Neither its global gauge-cumulant
summability nor membership of successive complete outputs in the
required local domain follows from (9). Those are still needed to
identify the renormalized local soft-mass coefficient on the critical
trajectory in B08.5 and to close C14/C15. The local spurion identity
does not award a construction point.
