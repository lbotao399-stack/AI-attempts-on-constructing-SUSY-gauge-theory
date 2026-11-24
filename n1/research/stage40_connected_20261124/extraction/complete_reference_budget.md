# Complete first-step reference budget for covariant extraction

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
extraction agent. Actual Wilson–Majorana first step.**

The extraction theorem must bound the whole output, including its
stationary action, Gaussian determinant, fine Pfaffian and retained
Gaussian. This note supplies those explicit reference bounds. The
remaining full compact connected interaction must still have its
proved joint coarse analytic norm; that unresolved premise is not
hidden inside a reference constant.

Use the actual stationary field, all positive domain selections and
complete coefficient convention of
[`coarse_composition_and_guard_support.md`](coarse_composition_and_guard_support.md).
In particular `M` bounds the full three-coordinate anchored stationary
series and `R_u=12 S_(4 beta) M` its rooted series. Use its constants
`C_comp,a,beta` and the stronger fine inverse constants
`Lambda_row,Lambda_root`. All original source reference terms remain
inside the connected interaction's forest Haar integral.

## 1. Exact scalar and quadratic reference of the full compact output

Let `H_u` be the complete Hessian of the original dimensionless
conditional action in the additive staircase coordinate `u`, at `u_*`.
Let `H_v` be the same full Hessian in the multiplicative stationary
coordinate `U=U_* exp(i v dot sigma/2)`. These matrices contain all
732 real nonforest coordinates per coarse cell.

The compact Gaussian identity uses the complete Gaussian integral,
not a Gaussian-ball probability. Its exact reference factor is

\[
\begin{split}
 &\left[\frac{e^{4/g^2}}{Z(4/g^2)}\right]^{4V_c}
   \frac{g^{732V_c}}{(16\pi^2)^{244V_c}}
   (2\pi)^{366V_c}\det(H_v)^{-1/2}
   e^{-\mathcal S_0(u_*;\bar U)/g^2}\\
 &\qquad\times
   3^{-6V_c}\frac{\operatorname{Pf}(CL_*)}{\operatorname{Pf}C}
       \exp\left[-\frac12\chi^TC
                 (3\mathbf1-3QG_*Q^\dagger)\chi\right].
\end{split}                                                    \tag{1}
\]

Here `L_*=D_W(m;U_*)+Q^dagger Q`, `G_*=L_*^(-1)`, and
`|m|<=1/2592`. The function `Z` is the exact positive scalar
normalizer

\[
 Z(t)=\sum_{n=0}^{\infty}\frac{(t^2/4)^n}{n!(n+1)!}.
                                                               \tag{2}
\]

The connected interaction multiplying (1) contains every actual
GOOD and rough contribution, all hard-cutoff factors and all original
source contacts. There is no factor `p_R` outside the full compact
Gaussian identity. The earlier GOOD-only formula had such a factor
because it normalized each Gaussian ball separately.

Let `B_v` denote just the Jacobian matrix of the coordinate relation
`exp(i u)=exp(i u_*) exp(i v)` at `v=0`. Stationarity, with the
actual normalized kernel denominator included, gives the exact
finite-matrix identities

\[
 H_v=B_v^T H_u B_v,\qquad
 \det B_v=\prod_e J(u_{*,e})^{-1},\qquad
 J(u)=\left[\frac{\sin(|u|/2)}{|u|/2}\right]^2.
                                                               \tag{3}
\]

The second identity follows from exact left invariance of Haar
measure: `J(u) du=J(v) dv` and `J(0)=1`. Consequently

\[
 -\frac12\operatorname{Tr}\Log H_v
      =-\frac12\operatorname{Tr}\Log H_u
                         +\sum_e\log J(u_{*,e}).             \tag{4}
\]

The real branches are positive, and their common analytic
continuation is fixed by the established small stationary domain.
Thus (4) identifies the exact Gaussian determinant with the
additive-coordinate determinant and Haar factors controlled by the
earlier curved operator theorem; neither one is omitted.

The logarithm of (1) has the explicit extensive constant

\[
 k(g)V_c,\qquad
 k(g)=732\log g-610\log2-122\log\pi-6\log3
              +\frac{16}{g^2}-4\log Z(4/g^2).                \tag{5}
\]

All remaining reference terms are precisely the stationary action,
the two terms in (4), the fine Pfaffian logarithm and the retained
quadratic shown in (1).

## 2. Complete stationary action, including its absolute scalar value

There is an elementary complete bound for the first Wilson action
and the actual normalized-kernel potentials before stationary
substitution. Work at a local independent fine/coarse component
radius at most `1/960` about a real staircase field.

A fine plaquette contains at most eight increment exponentials
when both its staircase coarse links and its relative fine links
are varied. Its full Wilson scalar `2(2-tr_2 U_p)` has coefficient
majorant at most

\[
             4+4e^{12/960}<12.                              \tag{6}
\]

This includes its scalar constant. There are `6*81=486` fine
plaquette anchors per coarse cell.

For one normalized kernel, retain its complete difference from the
staircase constant `log[e^(4/g^2)/Z(4/g^2)]`. In forest variables an
averaging path has three nonforest increments and one staircase
coarse transport. Factoring its unitary staircase value leaves at
most five increment exponentials, including the inverse coarse
increment. This is inside the twenty-factor majorant of
[`exact_normalization.md`](../../stage35_followup_20261124/kernel_normalization/exact_normalization.md),
sections 3–4. The logarithmic kernel difference multiplied by
`g^2`, which is its dimensionless action potential up to sign,
has the complete coefficient bound

\[
 \frac{600}{480^2}+\frac{324000}{480^3}
        +\frac{5400}{16\cdot480^2}
                   =\frac{43}{6144}<1,
 \qquad 0<g\le1/4.                                         \tag{7}
\]

Fixed unitary coarse transports conjugate the generators and do not
change the word majorants. The determinant, square root and exact
normalizer logarithm are all included in (7). The coefficient 600
also counts every quadratic coefficient: the full twenty-position
first variation costs at most `3*20^2/2=600`. Thus this bound is
for the complete potential, not only its nonlinear remainder.
There are four such kernels per coarse cell.

Assign each of these local atoms its complete one-cell collar when
needed. It has at most `81*81=6561` fine sites. A fixed fine root
can belong to collars anchored in at most 81 coarse cells. The
complete rooted fine-support budget, at weight `4a`, is therefore
bounded by

\[
 81(486\cdot12+4)e^{4a\cdot6561}
                       =472716e^{26244a}.                   \tag{8}
\]

The full stationary substitution meets the local analytic radius
with the strict slot margins of the composition theorem. Its
root-attachment proof applies to these scalar atoms as well. A
sufficient bound on the entire actual stationary action is

\[
\boxed{
 \|\mathcal S_0(u_*;\bar U)\|_{\rm fine\ root,4\beta}
          \le C_{\rm comp},472716e^{26244a}.}
                                                               \tag{9}
\]

Its contribution to the logarithm of the physical density is the
right side of (9) divided by the actual `g^2`. No gauge coupling
has been absorbed into a supposedly small remainder.

## 3. Full additive-coordinate Gaussian determinant

For precision, the scalar logarithm constant used here is completely
specified by the existing finite-support inverse construction. The
actual composed Hessian input is

\[
\begin{split}
 c_g&=\frac1{8M_g},\qquad
 H_g=12(2A_2+11000000+2B_3r_*),\qquad \beta_g=a_0/2,\\
 \rho_g&=\rho_0\min\{1/2,[8M_gH_g]^{-1}\}.
\end{split}                                                    \tag{10}
\]

Every constant on the right is the explicitly selected one in
[`composed_reference_atoms.md`, equations (6)–(8)](../../stage35_followup_20261124/gauge/composed_reference_atoms.md).
That proof verifies these hypotheses for the actual Hessian after
the complete stationary substitution. They are not assumed bounds
for an unspecified matrix.

For these inputs make the following finite selections, exactly as
in the inverse/logarithm theorem. Put

\[
\begin{split}
 \lambda_g&=2H_g^2/c_g,
 &q_g&=\sqrt{1-c_g^2/(4H_g^2)},\\
 B_{\ell,g}
    &=\frac{\sqrt{12}(2\ell+1)^2}{\lambda_g}
                       \frac{1+q_g}{(1-q_g)^3},
 &t_{\ell,g}&=eH_g e^{-\beta_g\ell/2}.
\end{split}                                                    \tag{11}
\]

Take the least integer `ell>=16` such that
`H_g exp(-beta_g ell)<=c_g/2` and `t_(ell,g) B_(ell,g)<=1/32`.
Take the least positive integer `N_g` such that
`sqrt(12)(2N_g ell+1)^2 q_g^(N_g)<=1/32`, and set
`V_g=(4N_g ell+3)^4`.
Take its positive support exponent
`a_g<=min{1,beta_g/4,log(4/3)/V_g}` and analytic radius
`s_g<=rho_g/(48V_g)`.
Finally set

\[
 J_{\ell,g}=16eH_g e^{-\beta_g\ell/4}
       \frac{1+11e^{-\beta_g/4}+11e^{-\beta_g/2}
                         +e^{-3\beta_g/4}}
            {(1-e^{-\beta_g/4})^5}.                         \tag{12}
\]

Equations (25) and (29) of the inverse/logarithm theorem give the
following fully explicit fine-rooted logarithm bound, including
its absolute scalar constant:

\[
\boxed{\begin{split}
 L_g={}&12e^{a_g}|\log\lambda_g|
       +12V_g\frac83\lambda_g B_{\ell,g}
                                  \left(\frac{12}{11}\right)^2\\
 &+\frac{132}{10}\left[
       \frac{144}{121}V_g\frac83B_{\ell,g}t_{\ell,g}
         +\frac{12}{11}\frac83B_{\ell,g}J_{\ell,g}
                      \right],\\
 &\hspace{14mm}
 \|\operatorname{Tr}\Log H_u\|_{\rm fine\ root,a_g}\le L_g.
\end{split}}                                                   \tag{13}
\]

The trace is always over the actual 732 coordinates per cell.
The number twelve in this bound is an upper bound on the complete
internal multiplicity at a fine anchor, not extra integration
variables. The selections are finite, positive and independent of
volume. The Gaussian contribution from this part of (4) is `L_g/2`.

## 4. Stationary Haar logarithm and the complete fine Pfaffian

The absolute sine series and `(2n)!>=2^n n!` give, after the
complete stationary substitution,

\[
 \|J(u_*)-1\|_{\rm anchored}
       \le e^{M^2/4}-1<\frac12.
                                                               \tag{14}
\]

Indeed the coefficient majorant of `sin(sqrt(u dot u)/2)` divided
by `sqrt(u dot u)/2` is at most `exp(M^2/8)`, and squaring gives
(14). Use the full analytic series in `u dot u`; no complex
conjugation of an analytic argument is inserted. Rooting one of
the two mean factors in `u dot u` costs at most `2 M R_u`.
The complete logarithm therefore has rooted bound

\[
\boxed{
 C_J=\frac{M R_u e^{M^2/4}}{2(2-e^{M^2/4})},
 \qquad
 \left\|\sum_e\log J(u_{*,e})\right\|_{\rm fine\ root,4\beta}
                         \le C_J.}
                                                               \tag{15}
\]

This is the second term in (4), with every link and its full
stationary support retained.

For the fine Pfaffian use the stronger finite-range constants
`lambda,N,V_N,B_16^sup` of the global Majorana atom theorem and its
joint auxiliary-radius version in the composition proof. There is
no long-atom remainder before stationary composition. Grouping the
full logarithmic power series in blocks of length `N` gives

\[
\boxed{
 L_f=12e^{4a}|\log\lambda|
           +12V_N\frac83\lambda B_{16}^{\rm sup}
                                \left(\frac{12}{11}\right)^2.}
                                                               \tag{16}
\]

This is the absolute logarithm bound, not only a bound on its
variation from the staircase. The same complete root substitution
then gives

\[
 \left\|\log\frac{\operatorname{Pf}(CL_*)}{\operatorname{Pf}C}
       \right\|_{\rm fine\ root,4\beta}
                         \le\frac12C_{\rm comp}L_f.          \tag{17}
\]

The factor one half is the exact fine Pfaffian logarithm. Its
orientation and analytic branch follow from the full lifted gap;
no physical retained Pfaffian is divided out.

## 5. The full retained reference Gaussian

The retained-radius-two norm of `chi^T C chi/2` at one coarse
root is exactly 24 in the pinned basis. The diagonal part of the
reference quadratic in (1) consequently costs at most
`72 exp(4 beta)` in the fine-root convention.

For its nonlocal part use the actual finite forest kernels and
all three root placements in `Q G_* Q^dagger`. The full row and
rooted bounds of each averaging kernel are at most 216; every
spinor/color entry is included. The complete coefficient budget is

\[
\boxed{
 C_\chi=72e^{4\beta}
       +6C_{\rm comp}\,216^2
                  (2\Lambda_{\rm row}+\Lambda_{\rm root}).}
                                                               \tag{18}
\]

The factor six is exactly `(3/2)*2^2`. This bounds the entire
retained Gaussian logarithm, including its mass, first derivative
and full higher-displacement kernel. Its source-free scalar is zero.
All central original-source cross and contact terms instead belong
to the actual integrated marked interaction. They must not be added
again to (18) or pulled out of its forest Haar integral.

## 6. A usable complete-output constant and the running bounds

Let `epsilon_compact(g)` denote the **proved complete joint** fine-rooted
norm of the normalized compact connected interaction multiplying (1),
with all source references already integrated as required. Choose the
common coarse analytic radius below `rho_comp,s_g` and the established
radius of that interaction. Choose a common extraction exponent
`a_ext>0` such that `4a_ext<=min{4 beta,a_g}` and below its support
exponent. These are reductions of actual positive domains; they are
not inferred from fixed-real coefficient bounds.

The fine-to-coarse conversion of the extraction theorem costs at
most 81. The entire logarithm, including every term of (1), then
has the following explicit coarse-rooted budget:

\[
\boxed{\begin{split}
 \epsilon_{\rm full}(g)
   ={}& e^{4a_{\rm ext}}|k(g)|\\
    &+81\left[
      \epsilon_{\rm compact}(g)
       +\frac{C_{\rm comp}\,472716e^{26244a}}{g^2}
       +\frac12L_g+C_J+\frac12C_{\rm comp}L_f+C_\chi
          \right].
\end{split}}                                                   \tag{19}
\]

The constant in (5) is already per coarse cell, which is why it
does not receive the factor 81. Formula (19) includes the entire
running vacuum coefficient and all reference normalizations.

If the additional atomwise covariance premise of the older
[`full_covariant_extraction.md`](full_covariant_extraction.md) is
proved, use `epsilon_full(g)` and `a_ext` in that conditional scheme.
Its conditional running bounds for the complete output are

\[
\begin{split}
 |\text{each of the six mass coefficients}|
       &\le\epsilon_{\rm full}(g)/2,\\
 |\text{each of the forty kinetic coefficients}|
       &\le\epsilon_{\rm full}(g)/(2a_{\rm ext}),\\
 \sum_{\text{all twenty-one curvature pairs}}
              |\text{coefficient}|
       &\le\epsilon_{\rm full}(g)/(8a_{\rm ext}\rho^2).
\end{split}                                                    \tag{20}
\]

The exact remainder has the complete bound (15) of that theorem
with the same full constant. The absolute vacuum coefficient is
also bounded by this constant and retains the explicitly known
piece (5). Every retained degree at least three comes only from
the marked interaction: all reference terms are scalar or
quadratic. Thus its sharper all-degree estimate uses
`81 epsilon_compact(g)` in (16) of the extraction theorem, with
every original source still present.

These bounds are one-step statements. They do not tune a critical
mass, show a small correction relative to a prescribed next-step
reference, or establish that the complete output lies in the next
input class. Those are separate induction and trajectory questions.
The fixed-real theorem alone did not establish this joint analytic
premise. The later
[complete coarse-analytic first-step theorem](../compact/complete_coarse_analytic_first_step.md)
supplies the guarded staircase branch below. It does not supply the
older atomwise covariance premise. The actual extraction uses
[full_output_finite_cutoff_extraction.md](full_output_finite_cutoff_extraction.md),
with its distinct finite-cutoff gauge bound and complete remainder.

## 7. The local-staircase Gaussian branch used by the guarded contour

The newer exact split keeps the Gaussian precision `H_E` at the local
staircase, with every stationary quadratic difference in the explicit
interaction. In this branch the reference prefactor has the same
`k(g)`, the same complete classical value `S_0(U_*;bar U)/g^2`, the
same full fine Pfaffian at `U_*`, and the same retained Gaussian as
above. Its Gaussian determinant is instead `det(H_E)^(-1/2)`.
The original Haar density in the local staircase coordinates and
the complete guarded Jacobian stay inside the normalized compact
interaction. There is **no separate stationary Haar term** `C_J` in
this branch. Equations (4), (15), (19) remain the alternative
stationary-Hessian identity; they are not added to the new split.

An explicit absolute determinant bound follows directly from the
local finite-polynomial construction in
[finite_collar_gaussian_coefficients.md](../quartic/finite_collar_gaussian_coefficients.md).
Use its constants `q_E,N_0,V_0,B,r=1/12,b_0`, with all the stated
local Hessian and coefficient-domain hypotheses. The complete scalar
logarithm is

\[
 \operatorname{Tr}\log H_E
   =\operatorname{Tr}I\log32
       -\sum_{n\ge1}\frac1n\operatorname{Tr}(I-H_E/32)^n.
                                                                  \tag{21}
\]

Group the powers in blocks of length `N_0`. The finite partial
inverse has row bound `B` and rooted bound `12V_0B`; the block
remainder has row bound `r` and rooted bound `12V_0r`. Dropping
`1/n<=1` after taking the complete absolute envelopes gives

\[
 \boxed{
 L_E=12e^{b_0}\log32
           +384V_0B\left(\frac{12}{11}\right)^2,
 \qquad
 \|\operatorname{Tr}\log H_E\|_{\rm fine\ root,b_0}\le L_E.}
                                                                  \tag{22}
\]

Indeed the rooted product sum is
`32[12V_0B/(1-r)+12V_0Br/(1-r)^2]`.
These finite local staircase atoms need no stationary substitution.
Their constant coefficient is retained, and no exterior-volume
determinant factor is used in place of (21).

Let `epsilon_guarded(g)` be the established joint fine-rooted norm of
the connected compact interaction in this exact staircase split,
including its full Haar density, guarded Jacobian, stationary
quadratic correction, and central original-source polynomial.
Choose the common radius and support exponent in the intersection
of the actual positive domains, including `4a_ext<=b_0`. The complete
output budget appropriate to this branch is

\[
 \boxed{\begin{split}
 \epsilon_{\rm full,E}(g)
  ={}&e^{4a_{\rm ext}}|k(g)|\\
   &+81\left[
      \epsilon_{\rm guarded}(g)
      +\frac{C_{\rm comp}\,472716e^{26244a}}{g^2}
      +\frac12L_E+\frac12C_{\rm comp}L_f+C_\chi\right].
 \end{split}}                                                   \tag{23}
\]

There is one Gaussian determinant and one Haar contribution in
(23), at their exact locations in the physical factorization.
The actual complete-output prescription in
[full_output_finite_cutoff_extraction.md](full_output_finite_cutoff_extraction.md)
uses this complete constant, its equations (5), (10), (12) on the
independent-volume family, and its explicit dependent-basis bounds on
the smaller tori. No conditional atomwise scalar estimate is substituted
for those bounds. All retained degrees at least
three still arise only from the connected interaction and obey the
sharper bound based on `81 epsilon_guarded(g)`.
