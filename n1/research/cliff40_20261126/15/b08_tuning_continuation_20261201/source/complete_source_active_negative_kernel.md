# An original negative-cap kernel seen by every magnetic spinor output

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Issue149, task `cliff40-15`, original Wilson–Majorana B08.3.
Research input: `921a1441fc3c99e454e96e083ce8881ceb7313ac`.
The distinct mathematical review is recorded separately.

The preceding [full-source kernel calculation][old-kernel] exhibited
four zero modes on which all five source rows vanished. It explicitly
did not classify the kernel or claim that this cancellation was
universal. The present construction gives the opposite behavior at
the actual lower cap: the complete magnetic source is injective on
four exhibited zero modes. The background belongs to the original
link space, and the field satisfies its original antiperiodic seam.
No physical field, integration variable, source or action is changed.

This is a configurationwise obstruction to a uniformly bounded
source inverse. It is not a sign calculation for the integrated Ward
numerator, a counterexample to mass tuning, or a completion award.
In particular the two-gluino Pfaffian cofactors vanish at this
four-dimensional kernel. Four source insertions saturate it instead.

## 1. Exact original links, full field and all clovers

Use the source's anti-Hermitian generators
`T_j=-i sigma_j/2`, with `-2 Tr(T_i T_j)=delta_ij`, and its four
Euclidean Clifford matrices. The symbols `T_j` in this paragraph are
the color generators; the covariant shifts below retain their original
direction labels. Take any odd admitted period, so `3|N`, `N>=39`.
Every link is constant on the original four-dimensional periodic
gauge lattice:

\[
\begin{aligned}
U_0&=2T_3=-i\sigma_3,\\
U_1&=\frac{\sqrt{15551}\,I+2T_1}{\sqrt{15552}},\\
U_2&=\frac{\sqrt{15551}\,I+2T_2}{\sqrt{15552}},\\
U_3&=I.
\end{aligned}
\tag{1}
\]

Every matrix in (1) is in SU(2): its unit norm and determinant use
exactly `15551+1=15552`. The two nontrivial spatial adjoint rotations
have cosine `7775/7776` and sine `sqrt(15551)/7776`.

For an arbitrary full four-component spinor `u_a`, set the original
adjoint-valued test field to

\[
\lambda_a(x)=(-1)^{x_0}
\left[
 \frac{\sqrt{15551}}2 T_1(\gamma_2u)_a
-\frac{\sqrt{15551}}2 T_2(\gamma_1u)_a
+T_3u_a
\right].
\tag{2}
\]

No condition is imposed on the spinor `u_a`. For odd `N`,
`(-1)^(x_0+N)=-(-1)^x_0`. Thus (2) has precisely the original
antiperiodic temporal continuation and periodic spatial continuation.
The forward seam at `x_0=N-1` and backward seam at `x_0=0` give the
same temporal character `-1` as an interior hop. On the three color
coefficients the complete temporal shift is therefore
`diag(1,1,-1)`, and its centered skew part is zero.

Multiplying all four ordered leaves in each of the six original
clovers, with `F=(sum_leaves(P-P^dagger))/8`, gives

\[
\begin{gathered}
F_{01}=F_{02}=F_{03}=F_{13}=F_{23}=0,\\
F_{12}=\frac{15551}{60466176}\,T_3.
\end{gathered}
\tag{3}
\]

These are evaluations, not deleted planes. The temporal plaquettes
are nontrivial; their four anti-Hermitian clover contributions cancel.
The nonzero coefficient is exactly
`1-(7775/7776)^2=15551/7776^2`.

## 2. Complete Wilson action and the original source values

Apply the original matrix

\[
D_W(m)=m+4-\frac12\sum_{\mu=0}^3
[(I-\gamma_\mu)T_\mu+(I+\gamma_\mu)T_\mu^\dagger]
\tag{4}
\]

directly to (2). The complete twelve-dimensional color/spinor
matrix on this exact character has color-diagonal entries
`(m+1/7776)I`, `(m+1/7776)I`, `(m+2+2/7776)I`.
Its only off-diagonal entries, in the displayed color order, are

\[
\begin{aligned}
(D_W)_{13}&=\frac{\sqrt{15551}}{7776}\gamma_2,
& (D_W)_{31}&=-\frac{\sqrt{15551}}{7776}\gamma_2,\\
(D_W)_{23}&=-\frac{\sqrt{15551}}{7776}\gamma_1,
& (D_W)_{32}&=\frac{\sqrt{15551}}{7776}\gamma_1.
\end{aligned}
\tag{5}
\]

Here only the three already existing color coordinates are displayed;
each entry is a complete four-spinor matrix, with the spinor index
retained in (2). Formula (5) is an exact verification of the original
operator on an original full-lattice field, not a replacement theory.
The first two rows yield the required eigenvalue using
`sqrt(15551)/7776=(2/7776)(sqrt(15551)/2)`.
The third row uses

\[
\left(m+2+\frac2{7776}\right)
-2\frac{\sqrt{15551}}{7776}\frac{\sqrt{15551}}2
=m+\frac3{7776}=m+\frac1{2592}.
\tag{6}
\]

Consequently, at every original site and every spinor output,

\[
D_W(m)\lambda=\left(m+\frac1{2592}\right)\lambda,
\qquad D_W(-1/2592)\lambda=0.
\tag{7}
\]

The five original source rows are evaluated directly from all
clovers in (3), with the conventions of the
[complete inside-clover identity][inside]:

\[
\begin{aligned}
\chi^E_a(x)&=0,
& (T_0)_a(x)&=0,\\
\chi^B_a(x)&=\chi_a(x)
=(-1)^{x_0}\frac{15551}{60466176}(\gamma_1\gamma_2u)_a,\\
(S_0)_a(x)&=(-1)^{x_0}\frac{15551}{60466176}
                  (\gamma_0\gamma_1\gamma_2u)_a.
\end{aligned}
\tag{8}
\]

Both nonzero Clifford products are unitary. In particular the map
from all four entries of `u_a` to `chi_a(x)` is invertible. The original
spatially summed source multiplies (8) by exactly `N^3`; it does not
cancel. In the color norm specified above, the exact pointwise norms
are

\[
\begin{aligned}
\|\lambda(x)\|^2&=\frac{15553}{2}\|u\|^2,\\
\|\chi(x)\|^2&=\frac{15551^2}{7776^4}\|u\|^2,\\
\frac{\|\chi(x)\|^2}{\|\lambda(x)\|^2}
&=\frac{2\,15551^2}{15553\,7776^4}>0.
\end{aligned}
\tag{9}
\]

Hence no finite constant can bound the norm of this complete source
row applied to every original field by the norm of `D_W(-1/2592)`
applied to that field, uniformly over all original links. Retaining
the source does not remove this singularity. This conclusion uses
all four spinor outputs and a mass inside the unchanged cap.

## 3. At the admitted period 39 these are all zero modes

The preceding construction applies to every odd admitted period.
For the exact statement about saturated Grassmann coefficients it
suffices to establish the full kernel at the admitted period `N=39`.

Keep the temporal link in (1) and continuously set both spatial
links to the identity, keeping the actual bare mass exactly
`m=-1/2592` throughout this comparison. At that reference the complete lattice matrix
is diagonal in all original Fourier characters. Its two charged color
phases in time are `p_0+pi`, and its third color phase is `p_0`, where
`p_0=(2j+1)pi/39`. Every spatial phase is `2j pi/39`.
All `39^4=2313441` characters and all three colors are retained.

Away from the character `p_0=pi`, `boldsymbol p=0`, at least one
sine is nonzero and has absolute value at least `sin(pi/39)`.
The reference Wilson matrix is normal, with its complete squared
singular value on each color block equal to
`(m+sum_mu(1-cos phase_mu))^2+sum_mu sin(phase_mu)^2`.
Thus its smallest singular
value on any such character is greater than `2/39`. The last bound
uses strict concavity of sine on `(0,pi/2)`:
`sin(pi/39)>2/39`. If all four sines are zero, odd spatial period
forces all spatial phases to zero, and the temporal phase belongs
to the already displayed character. Thus no character was omitted
from this argument.

For a single original Wilson hop, replacing an identity link by
one of the two spatial rotations changes its full spinor/color
operator norm by at most

\[
\|\operatorname{Ad}(U_j)-I\|
=\sqrt{\frac2{7776}}=\frac1{\sqrt{3888}}.
\tag{10}
\]

This follows by unitary diagonalization of the full Hermitian
`gamma_j`; its eigenvalues are `+1,-1`, and the two resulting whole
hop differences are the original rotation difference or its adjoint.
No spinor output is omitted in taking the operator norm. Both changed
directions therefore cost at most `1/sqrt(972)`. The exact rational
inequality

\[
\frac2{39}>\frac1{\sqrt{972}},
\qquad 4\cdot972=3888>1521=39^2
\tag{11}
\]

preserves invertibility at every other character, at the actual
mass `-1/2592`.

The complete determinant of the exceptional twelve-dimensional
matrix (5), evaluated before any specialization of `m`, is

\[
\det D_W(m)|_{(\pi,\mathbf0)}
=\left(m+\frac1{7776}\right)^4
 \left(m+\frac1{2592}\right)^4(m+2)^4.
\tag{12}
\]

At `m=-1/2592` its kernel is exactly the four independent vectors
in (2). There is no Jordan enlargement: the three distinct real
eigenvalues are `m+1/7776`, `m+1/2592`, `m+2`, each with four
independent spinors. Equations (10)–(12) therefore prove that the
entire original `27761292`-coordinate matrix at `N=39` has precisely
four zero modes, rather than merely showing singularity in a smaller
auxiliary matrix.

## 4. Full source saturation and the Pfaffian boundary

Use the inherited explicit Clifford representation and
`C=gamma_0 gamma_2`. Its Pfaffian is `-1`. On the complete
twelve-coordinate character, the charge matrix is the original
`C tensor I_3`, also of Pfaffian `-1`. The normalized Berezin
measure therefore has the original convention `d_C lambda`.
The full normalized partition polynomial of this character is

\[
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
=\left(m+\frac1{7776}\right)^2
 \left(m+\frac1{2592}\right)^2(m+2)^2.
\tag{13}
\]

In (13), as in the inherited source sewing identity, `C` denotes
the charge matrix on the full coordinates being integrated.
The polynomial is monic and its square is (12), fixing its sign.
The third-color inverse block on an invertible chart is exactly

\[
\bigl(D_W(m)^{-1}\bigr)_{33}
=\frac{m+1/7776}{(m+1/2592)(m+2)}I_4.
\tag{14}
\]

The entire magnetic source has only that color row, by the complete
evaluation (3). Multiplying (14) by the normalized partition shows
that every two-gluino source cofactor vanishes at `m=-1/2592`.
This also follows without a chart: a two-variable insertion cannot
saturate a four-dimensional zero-mode space.

For all four ordered spinor source outputs the exact polynomial
calculation instead gives

\[
\int d_C\lambda\,e^{-\lambda^TCD_W(m)\lambda/2}
       \chi_1\chi_2\chi_3\chi_4
=-\left(\frac{15551}{7776^2}\right)^4
       \left(m+\frac1{7776}\right)^4.
\tag{15}
\]

Equation (15) integrates all twelve character coordinates. It is a
finite source identity used to establish saturation, not the full
interacting gauge integral. Its sign uses exactly the displayed
charge and ordered Berezin convention. The four-index labels in
(15) mean the complete exterior product of the four original spinor
outputs; no spinor is selected or dropped. In particular its value
at the lower cap is

\[
-\frac{16\,15551^4}{7776^{12}}\ne0.
\tag{16}
\]

The same nonvanishing conclusion holds for the corresponding four
original local current insertions in the entire `N=39` Grassmann
integral at this background. Indeed all other original characters
are nonsingular by (10)–(12). The Berezin factor of the entire
complementary character space is nonzero, with non-real conjugate
characters paired in the full Majorana form. This does not assign
separate Pfaffians to individual non-real characters. The four source
restrictions to the four-dimensional
kernel form an invertible matrix by (8). Expanding the entire
Grassmann exponential, all surviving terms use the four kernel
coordinates from the four sources and all remaining coordinates
from the complete action. Thus no remaining sector is discarded.
No value or sign is assigned to the subsequent original Haar
integral from this nonvanishing background coefficient.

For masses approaching `-1/2592` from inside the cap, (7) and (8)
also exhibit a pole in the complete source composed with the
configurationwise inverse. The normalized Pfaffian has a second
order zero there, while the two-source cofactor has a first order
zero; (13)–(15) display the exact cancellation. This is why the
inverse obstruction cannot be promoted to a divergence or sign
claim for the signed integrated physical correlator.

## 5. The same obstruction at every negative mass in the original cap

The integer example above has an exact extension that does not require
choosing a different mass domain. For any original
`-1/2592<=m<0`, use

\[
\begin{aligned}
U_0&=2T_3,& U_3&=I,\\
U_1&=\sqrt{1+m/6}\,I+\sqrt{-2m/3}\,T_1,\\
U_2&=\sqrt{1+m/6}\,I+\sqrt{-2m/3}\,T_2,\\
\lambda_a(x)&=(-1)^{x_0}\left[
\sqrt{1+m/6}\{T_1(\gamma_2u)_a-T_2(\gamma_1u)_a\}
+\sqrt{-2m/3}\,T_3u_a\right].
\end{aligned}
\tag{17}
\]

For every odd admitted period, the complete results are

\[
\begin{gathered}
D_W(m)\lambda=0,\qquad
F_{12}=-\frac{m(m+6)}9T_3,\\
F_{01}=F_{02}=F_{03}=F_{13}=F_{23}=0,\\
\chi^E_a=(T_0)_a=0,\\
\chi^B_a(x)=\chi_a(x)=
-(-1)^{x_0}\frac{m(m+6)}9\sqrt{-2m/3}
                         (\gamma_1\gamma_2u)_a,\\
(S_0)_a(x)=(\gamma_0\chi(x))_a,\\
\|\lambda(x)\|^2=(2-m/3)\|u\|^2,\qquad
\frac{\|\chi(x)\|^2}{\|\lambda(x)\|^2}
=-\frac{2m^3(m+6)^2}{81(6-m)}>0.
\end{gathered}
\tag{18}
\]

All six clovers are evaluated before simplifying (18). At `N=39`
the perturbation bound in section 3 is uniformly
`2 sqrt(-2m/3)<=1/sqrt(972)`. The exceptional character has the three
distinct eigenvalues `0`, `2m/3`, `m+2`, each with four independent
spinors. Thus the full kernel is exactly four-dimensional at every
negative cap mass in (17); the complete four-current exterior
coefficient saturates it and is nonzero.

This also gives an essential, not merely isolated, inverse
obstruction at each such fixed bare mass. Hold the bare mass fixed
and vary the parameter of the link family (17) towards that mass.
The mass-affine identity (4) makes the eigenvalue on the displayed
field exactly the difference between the fixed bare mass and the
link-family parameter. The two other exceptional eigenvalues stay
away from zero, and the bound in section 3 keeps every remaining
character invertible. The magnetic source on this field tends to
the nonzero value in (18). Its composition with the original inverse
therefore has unbounded operator norm along invertible backgrounds.
Continuity on each invertible chart makes every finite lower
threshold persist on an open set of original links, which has
positive Haar measure. This establishes infinite Haar essential
supremum at every fixed negative cap mass for `N=39`.

The positive Wilson weight and absolute Pfaffian are nonzero on
each of those open invertible charts, so they do not remove this
essential-supremum obstruction. This is solely a statement about
the proposed configurationwise inverse norm; it neither replaces
the original signed physical law nor claims divergence of an
integrated Pfaffian cofactor.

## 6. Verification and scope

`verify_complete_source_active_kernel.py` has two primary exact
groups. The first evaluates every original link, all 24 clover
leaves, the complete Wilson action, every source row and all four
spinor columns, including the actual odd-period seam and the exact
whole-negative-cap polynomial extension. The second
computes the full character Pfaffian and its two/four-source
cofactors as polynomials, checks the singular chart and the exact
period-39 lower-gap arithmetic, and retains the complete original
coordinate count. The full-period nonsingularity proof is the
analytic argument in section 3, not a numerical construction of a
27761292 by 27761292 matrix.

The program is read-only; it emits a deterministic receipt. These
results exclude an unconditional source-annihilation or raw inverse
argument on the original negative cap. They do not exclude an
integrated signed estimate retaining all Pfaffian minors, source
contacts and independent histories. Neither a negative Ward
numerator nor an admissible critical/residual sequence is proved.
New completion credit is zero; the reviewed score remains `1012/25`.

[old-kernel]: ../../b08_actual_tuning_20261201/residual/complete_source_on_negative_mass_kernel.md
[inside]: ../../b08_bv_signed_overlap_20261201/source/complete_inside_clover_source_identity.md
