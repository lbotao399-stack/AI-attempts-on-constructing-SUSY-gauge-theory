# A local positive reference with the complete stationary shift in its interaction

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This note supplies a local real reference for the absolute guarded contour.
Every constant and nonconstant coefficient of the actual stationary shift
stays in the explicit analytic interaction. In particular, a constant
stationary field is not treated as a finite-support background function.
The positive reference uses only the actual local staircase reconstruction.

The inputs are the complete averaged compact decomposition, Sections 1 and 3
of [shifted_compact_coercivity.md](../curved/shifted_compact_coercivity.md),
the exact [compact cycle homotopy](compact_cycle_homotopy.md), and the complete
stationary composition theorem in
[coarse_composition_and_guard_support.md](../extraction/coarse_composition_and_guard_support.md).

## 1. Local reference and the entire linear term

Fix an admissible real coarse field and denote its staircase refinement by
\(E\). Keep the original full compact coordinates
\[
 U_e=E_e\exp(iv_e\cdot\sigma/2),\qquad |v_e|\le2\pi.
 \tag{1}
\]
Let \(s_\ell(0,U)\) run over every Wilson plaquette term and every full
dimensionless normalized-kernel term at this real coarse base. The superscript
\({}^{(1)}\) below means its complete homogeneous linear Taylor part in all the fine
coordinates in its support. Define
\[
 S_E(v)=\sum_\ell\left[
 s_\ell(0,Ee^{iv\cdot\sigma/2})-s_\ell(0,E)
 -\left(s_\ell(0,Ee^{iv\cdot\sigma/2})\right)^{(1)}\right].
 \tag{2}
\]
The staircase need not be stationary. Its complete first derivative is
therefore subtracted in (2) and will be restored in the exact interaction
identity below. It is not assumed to vanish.

The relative plaquette comparison is
\[
 S_{\mathrm{rel},E}(v)=
 2\sum_p\|1-E_p^{-1}(Ee^{iv\cdot\sigma/2})_p\|^2
 +\sum_a V_{g,a}(\bar U,Ee^{iv\cdot\sigma/2}).
 \tag{3}
\]
It has the exact positive decomposition of the averaged compact proof,
including on every nonforest link the term
\(\|1-e^{iv_e\cdot\sigma/2}\|^2/1704\).
All remaining summands are nonnegative and have zero value and gradient at
zero. Each remains supported in its original one-cell neighborhood.

For one plaquette the exact difference between its physical and relative
actions is
\[
 -2\operatorname{Tr}[(E_p-1)(E_p^{-1}U_p-1)].
 \tag{4}
\]
If every coarse plaquette obeys \(\|E_p-1\|\le\delta\), subtracting the
entire first Taylor term in (4) leaves a remainder with absolute value at
most \(24\delta\sum_{e\in p}|v_e|^2\). This is precisely the
\(\eta=0\) case of the proved compact curvature comparison: a second
directional derivative of the four-link word is at most \(48\delta\),
and Taylor's integral remainder supplies the factor one half. Every fine
link belongs to six plaquettes. The sum of these error constants at one
link is therefore at most \(144\delta\).

Impose
\[
                    \delta\le\frac1{490752\pi^2},
             \qquad 490752=144\cdot3408.
 \tag{5}
\]
Add \(24\delta\sum_{e\in p}|v_e|^2\) to each curvature remainder and
subtract the same total from half the on-site term in (3). The resulting
identity expresses (2) as
\[
 S_E(v)=2h\sum_e\|1-e^{iv_e\cdot\sigma/2}\|^2
                         +\sum_A P_{E,A}(v),
 \qquad h=\frac1{6816},\quad P_{E,A}\ge0.
 \tag{6}
\]
Indeed the unused on-site bracket is
\[
 \frac1{3408}\|1-e^{iv_e\cdot\sigma/2}\|^2
     -\left(\sum_{p\ni e}24\delta\right)|v_e|^2\ge0,
 \tag{7}
\]
by \(\|1-e^{iv\cdot\sigma/2}\|^2\ge |v|^2/\pi^2\) and (5).
All compensating terms cancel exactly. Every atom in (6) is zero with zero
gradient at the vacuum, and every atom depends only on the original finite
fine and staircase coarse supports. No stationary field occurs in (6).

Writing \(H_E\) for the full Hessian of (2), any deletion or interpolation
of its non-on-site positive atoms consequently preserves
\[
                 hI\le H_E^{\mathrm{cut}}\le H_E\le25I.
 \tag{8}
\]
For the upper bound, the relative action is at most
\((217/18)\sum_e|v_e|^2\), and the curvature remainder has Hessian norm
at most \(288\delta\); hence
\(\|H_E\|\le217/9+288\delta<25\).
The original physical Hessian at the staircase equals \(H_E\), because
the subtractions in (2) are exactly constant and linear.

The actual one-cell supports contain at most \(81\cdot732=59292<244^2\)
real scalar coordinates in any row, with fine-anchor distance at most
twenty. Thus the real absolute row and column sums of \(H_E\) are below
\(25\cdot244=6100\). Its staircase coarse dependence has the same
finite original transport supports. This verifies the real locality and
matrix assumptions of the finite-collar Gaussian theorem, with slack in
its stated bounds \(1/13632\) and 26.

An explicit analytic radius can be supplied as well. Take
\(r_1=10^{-6}\), \(r_{\mathrm{sub}}=r_1/16\), and
\(\beta\le\log2/194481\), as below. The independent local coarse
and fine word majorant 128, differentiated in its entire second fine
degree, gives the conservative complete coefficient row bound
\[
                M_H=\frac{512\cdot1176490}{r_1^2}.
 \tag{8a}
\]
The factor two for a second derivative and the factor two for the
reserved finite support weight have both been included. Every coefficient
of \(H_E(z)-H_E(0)\) has positive local coarse degree. Therefore the
positive radius
\[
 \rho_E=r_{\mathrm{sub}}
       \min\left\{1,\frac1{27264M_H}\right\}
 \tag{8b}
\]
gives a complete row and column difference at most \(1/27264\), hence
\[
          \sup_{|z_j|\le\rho_E}\|H_E(z)-H_E(0)\|
                                      \le\frac1{27264}.
 \tag{8c}
\]
This verification uses only the local staircase function; no stationary
mean or global inverse enters its support assignment. The whole 128
independent-slot verification is given in Section 3 below.

The complete nonlinear positive-atom budget used for GOOD integration can
be stated more sharply at component radius \(1/1920\). The original
relative averaged positive decomposition has absolute coefficient sum
below 5000 per cell, as in Section 2 of
[curved_good_covariance.md](../quartic/curved_good_covariance.md). Here the
stationary displacement is exactly zero: no shifted-relative-plaquette
or shifted-kernel errors are present. There is only one curvature defect
per fine plaquette. Its complete four-factor trace expression has budget
at most 32 at the doubled radius \(1/960\), with all fixed unitary
staircase factors retained. Deleting its homogeneous fine degrees zero
and one cannot increase its coefficient norm. Therefore the positive
list before quadratic compensation has cell-anchored budget
\[
                       5000+486\cdot32=20552.
 \tag{8d}
\]
All its supports lie in one cell neighborhood, so its coarse-cell rooted
budget is at most \(81\cdot20552=1664712\). Both signs of all
compensating quadratics must also be counted. By (5) their additional
rooted budget is bounded by
\[
              \frac{2\cdot81\cdot244\cdot3}
                          {3408\pi^2\cdot1920^2}<2.
 \tag{8e}
\]
Thus the complete positive-list budget, before any cancellation and
uniformly under its positive cuts, is bounded by
\[
                  \boxed{M_E=10^7\quad\text{at radius }1/1920.}
 \tag{8f}
\]
This is already rooted at a coarse cell. No additional factor 81 is
needed to use it in the coarse scalar action sum. This proof includes
every curvature compensation and uses the actual zero-displacement
endpoint of the earlier analytic comparison.

## 2. Independent analytic slots and the exact centering identity

Use the cutoff of the contour note, in these original local coordinates:
\[
 r_1=10^{-6},\qquad \tau=r_1^2,\qquad
 F_{A,e}(Ee^{iv\cdot\sigma/2})
       =\exp[\chi_e(Ee^{iv\cdot\sigma/2})A_e]E_e e^{iv_e\cdot\sigma/2}.
 \tag{9}
\]
For the moment the absolute displacement matrices \(A_e\) and the local
coarse increments \(z\) are independent analytic variables. They are not
assumed to solve a stationary equation. For one physical atom put
\[
\begin{split}
 P_\ell(z,A,w)&=s_\ell(z,e^A E e^{iw\cdot\sigma/2}),\\
 T_\ell(z,A,v)&=
 s_\ell(z,F_A(Ee^{iv\cdot\sigma/2}))
 -P_\ell(z,A,0)-P_\ell^{(1)}(z,A;v).
\end{split}
 \tag{10}
\]
All three slots in (10) refer to their full ordered matrix expressions.
The fine polynomial retains all first derivatives of the atom.

For every independent \(z,A\), the cutoff equals one near \(v=0\).
Consequently each \(T_\ell\) has zero fine value and gradient separately.
Its difference from the local reference is
\[
       Q_\ell(z,A,v)=T_\ell(z,A,v)-T_\ell(0,0,v).
 \tag{11}
\]
This difference has positive total degree in the independent displacement
or coarse slots, including when a subsequent displacement coefficient has
coarse Taylor degree zero.

Now substitute the complete actual absolute stationary map
\[
              A_e(z)=\log[U_{*,e}(z)E_e^{-1}].
 \tag{12}
\]
Its nonzero constant coefficients retain their complete connected coarse
supports. The actual stationary equation makes
\(\sum_\ell P_\ell^{(1)}(z,A(z);v)=0\). Equations (2), (10), and (11)
then give the exact identity
\[
 \boxed{\displaystyle
 S(z,F_{A(z)}(Ee^{iv\cdot\sigma/2}))-S(z,U_*(z))
       = S_E(v)+\sum_\ell Q_\ell(z,A(z),v).}
 \tag{13}
\]
Thus the full physical scalar factor is the exact mean action times the
positive local reference times the complete exponential of (11). In
particular, the nonzero staircase force subtracted in (2) is present with
the opposite sign inside (11). There is no exterior-volume bound on that
force or on the mean action.

## 3. Complete coefficient energy, including stationary constants

At independent displacement and coarse slot radii described in
[contour_centered_coefficient_energy.md](contour_centered_coefficient_energy.md),
the original physical atom and the full-mean function in (10) have complete
absolute coefficient budgets at most 128. This bound is taken before
substituting the stationary map and before the supremum over compact fine
coordinates. The denominator dichotomy of the contour theorem applies to
independent complex \(A\) as well: either all variables of an entire kernel
denominator remain real, or all are in the uniform zero-free near-unit
neighborhood.

One sufficient independent substitution radius is
\(r_{\mathrm{sub}}=r_1/16\). The doubled displacement slot radius
\(2r_{\mathrm{sub}}\), the separate fine radius \(r_1\), and a local
coarse radius at most \(r_{\mathrm{sub}}\) fit inside that 128 bound.
Choose \(0<\theta\le1\) and simultaneously reduce the real curvature
domain and the coarse coefficient radius so that every complete actual
displacement map has anchored three-generator coefficient norm at most
\(\theta r_{\mathrm{sub}}\), and every local coarse slot has radius at
most \(\theta r_{\mathrm{sub}}\). The explicit absolute-map reduction
in the extraction composition theorem supplies these bounds, including
the constant map atoms. Every monomial in (11) therefore gains at least
one factor \(\theta\).

Let \(W_\ell\) contain all nonforest links in the radius-three cell box
about the physical atom. If all its fine fields satisfy
\(|v_f|\le\sqrt\tau/4=r_1/4\), every guard equals one. Removing the
entire fine degrees zero and one from (10) gives the coefficientwise bound
\[
 \|Q_\ell(z,A(z),v)\|
             \le\frac{128\theta}{r_1^2}
                            \sum_{f\in W_\ell}|v_f|^2.
 \tag{14}
\]
For a monomial of fine degree at least two, reserve two factors for the
displayed squared norm and bound the others by the fine radius. This
uses the full absolute monomial sum and hence bounds every coefficient
separately before summation.

Otherwise one link in \(W_\ell\) has \(|v_f|>\sqrt\tau/4\).
The three centered terms have coefficient envelopes bounded by
\(128\theta\), \(128\theta\), and \(1024\theta/r_1\), since all
principal coordinates have magnitude below eight. Hence the same full
coefficient envelope obeys
\[
 \boxed{\displaystyle
 \|Q_\ell(z,A(z),v)\|
     \le\lambda_\ell\sum_{f\in W_\ell}|v_f|^2,
 \qquad
 \lambda_\ell\le\frac{16\theta}{\tau}(256+1024/r_1).}
 \tag{15}
\]
The right side dominates (14). Its compact supremum includes canceled
arithmetic averages, transition guards, and every principal-coordinate
boundary. It is not a real-part bound at one complex parameter.

There are 486 physical plaquettes and four physical kernels per cell.
A fixed nonforest link belongs to at most
\(490\cdot7^4=1176490\) of the complete guards. Thus
\[
 \sum_\ell\|Q_\ell(z,A(z),v)\|
 \le\frac{18823840\theta}{\tau}(256+1024/r_1)
                                      \sum_e|v_e|^2.
 \tag{16}
\]
This bound includes all stationary constants; no subtraction of a
frozen stationary reference has occurred.

For the rooted coefficient sum, roots in remote stationary supports must
also be counted. At support exponent \(\beta\le\log2/194481\), the
marked substitution lemma gives the sufficient full energy budget
\[
 \boxed{\displaystyle
 \theta\,1176490e^{194481\beta}
 \left[\frac{128}{r_1^2}
       +\frac{16(256+1024/r_1)}{\tau}\right]
 \left(1+\frac{2(R_A+R_u)}{r_{\mathrm{sub}}}\right).}
 \tag{17}
\]
Here \(R_A,R_u\) are the complete rooted three-generator bounds supplied
at the unreduced input domain, including constants and frozen local copies.
Use the theorem's simultaneous reduction so that the actual rooted map
bounds are at most \(\theta R_A,\theta R_u\), in addition to the
anchored reduction already imposed. The second
term in the last factor marks an actual map leg; the factor
\(n2^{-(n-1)}\le1\) at the doubled substitution radius sums every such
choice. All resulting supports contain the original fine guard and the
complete attached coarse supports.

## 4. A finite positive quadratic reserve

Take the following fixed reserve for each original physical atom:
\[
           \kappa=\frac{h}{16\pi^2\cdot1176490},
                       \qquad h=1/6816.
 \tag{18}
\]
No primitive physical atom is selected more than once in the exact product
of its factors \(1+(e^{-Q_\ell/g^2}-1)\). Therefore every selected family
of guard envelopes satisfies
\[
 \sum_{\ell\ \mathrm{selected}}2\kappa I_{W_\ell}
                       \le\frac{h}{8\pi^2}I.
 \tag{19}
\]
For a family of rough cores, delete precisely its complete positive
reference atoms in (6). Their Hessian sum is the original positive cut
matrix. Combining (8) and (19), the reference minus all cut and selected
analytic-envelope matrices retains
\[
              H_E-V\ge h\left(1-\frac1{8\pi^2}\right)I
                                      \ge\frac1{27264}I.
 \tag{20}
\]
Here \(V\) also contains the full diagonal blocks on the dummy Gaussian
coordinates, exactly as in the original rough identity. The last bound
is deliberately weaker. It is sufficient for the Gaussian comparison
with \(q=1417728\), without modifying any physical Hessian.

The individual coefficient envelopes needed to use (18) are proved in
[coefficient_energy_exponential.md](coefficient_energy_exponential.md).
In particular they do not follow by interchanging a sum of coefficient
norms and an \(L^p\) norm.

The complete quadratic part of (11) may stay in these interaction
factors. The reference Gaussian is then the actual local staircase
Hessian \(H_E\); a separate stationary-covariance change is unnecessary.
The full physical stationary Hessian remains in the exact density (13).

## 5. Scope and remaining matching

The real reference, the contour, and (13) are exact identities. Equations
(15)–(20) supply complete action coefficient envelopes and simultaneous
positive energy reserves. The Gaussian finite-collar comparison is still
needed for actual functional locality of \(H_E^{-1}\), and its small
constant covariance tail stays in the exact expansion.

A fine-variable exclusion tag for (11) is its original guard \(W_\ell\).
Remote coarse supports attached through (12) remain declared functional
supports, not extra integrated fine variables. They participate in full
support coalescence without imposing additional physical bad-cell tests.
This distinction preserves both the original integral and its rooted
coarse coefficient norm.

The final activity sum, the exact guarded Majorana/source factors, the
Haar pullback determinant, and all scalar normalizers must be matched
together before a varying-coarse-field conclusion is drawn. No repeated
interacting-scale closure is asserted here.
