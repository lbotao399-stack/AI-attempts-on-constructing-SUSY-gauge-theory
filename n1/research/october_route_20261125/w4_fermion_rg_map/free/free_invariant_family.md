# Exact free fermion family for the October ratio-three route

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Task: [Issue #118](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/118), work package W4; Wilson–Majorana route, interfaces to C15/C16/B08.
Canonical mathematical input: `82be13a88f2fc0b8f30fa39f2201da0fc538b63f`.
Route and note 15 input: `17afe8b9a789252b287ff4faab11af546ad16052`.
October reconstruction input: `42404cfdde804e3fbac854066dbb43e9c1c7cae3`.

This note proves a free, full-spinor calculation at the flat gauge field. The
centred block, its thermal signs, its exact Majorana Gaussian identity, and the
canonical field rescaling are those of [note 15, Q5–Q6′][note15]. Every
momentum image and every bilinear remains. The Grassmann algebra is not reduced.
The adjoint colour identity is retained throughout.

The continuum-blocked fermion family is an established construction, not a new
discovery here: see Bietenholz and Wiese, [hep-lat/9510026, equations (2.10)–(2.12)][bw].
The work below derives its normalization for the present ratio-three Majorana
kernel, gives exact repeated mass/kinetic maps, an explicit negative-mass
fluctuation gap, and complete-remainder and axial-defect bounds.

## 1. Exact map and conventions

Keep the route's positive kernel precision `a`. In note 15 the corresponding
precision is written `b`; this note uses `a` to avoid confusing it with the
October geometric block factor. `Q` is the centred ratio-three averaging map.
At the flat field its Fourier multiplier uses note 15's function

\[
u_L(p)=\prod_{\nu=0}^3\frac{\sin(Lp_\nu/2)}{L\sin(p_\nu/2)}.
\]

The quotient at a removable zero is its continuous value. The four spinor
indices remain in the Dirac operators; the Clifford matrices satisfy note 15's
Euclidean convention. The actual finite thermal momenta have an antiperiodic
time component. The continuous symbol at zero below is a renormalization
coordinate, not an extra thermal mode.

The route's unrescaled Gaussian output is

\[
D'=a-a^2Q(D_k+aQ^TQ)^{-1}Q^T.
\]

The canonical change of retained field is the exact one in note 15,
\(\chi=\sqrt3\,\chi'\), and therefore \(D_{k-1}=3D'\). Where the covariance
is defined, the full Schur identity gives

\[
D_{k-1}^{-1}=\frac1{3a}+\frac13QD_k^{-1}Q^T,
\tag{1}
\]

\[
D_{k-1}(p)^{-1}
=\frac1{3a}+\frac13
\sum_{\ell\in(\mathbb Z/3)^4}
u_3\!\left(\frac{p+2\pi\ell}{3}\right)^2
D_k\!\left(\frac{p+2\pi\ell}{3}\right)^{-1}.
\tag{2}
\]

The expression is tensor the identity in the three adjoint colours. No colour
or spinor sector is selected. The sum is over all 81 aliases. The exact identity
\(\sum_\ell u_3((p+2\pi\ell)/3)^2=1\) follows from the finite Fourier
orthogonality of the three centred coordinates in each direction.
When a norm bound uses a fine momentum length, choose that alias's representative
in \([-\pi,\pi]^4\). The periodic symbols and odd-centred squared filters are
unchanged; every such representative has length at least \(|p|/3\), or
\(|p|/3^j\) for the repeated block below.

For `j` consecutive ratio-three steps at the flat field, the centred integer
digits give exactly the centred block of side \(3^j\), and (1) gives

\[
D_{k-j}(p)^{-1}
=\frac{1-3^{-j}}{2a}
+3^{-j}\sum_{\ell\in(\mathbb Z/3^j)^4}
u_{3^j}\!\left(\frac{p+2\pi\ell}{3^j}\right)^2
D_k\!\left(\frac{p+2\pi\ell}{3^j}\right)^{-1}.
\tag{3}
\]

The constant is the entire finite geometric sum
\(a^{-1}\sum_{r=1}^j3^{-r}=(1-3^{-j})/(2a)\).
Thermal signs are compatible with every odd factor \(3^j\). Equations (1)–(3)
are covariance identities; the original Gaussian normalization and its
Pfaffian factors remain those of note 15 Q5. They have not been removed from
the physical density.

## 2. A complete invariant family

Use the route's still-unspecified reference notation \(D_{\mu,z}\), now with
an explicit choice. Here \(\mu\) is the continuum mass coordinate and \(z>0\)
is the continuum kinetic coefficient. Their relation to the zero-momentum
lattice coefficients is calculated in Section 3; it must not be assumed.

For real momentum in \([-\pi,\pi]^4\), set

\[
D_{\mu,z}(p)^{-1}
=\frac1{2a}
+\frac1z\sum_{n\in\mathbb Z^4}
\left\{\prod_{\nu=0}^3
\left[\frac{2\sin(p_\nu/2)}{p_\nu+2\pi n_\nu}\right]^2\right\}
\left[\mu+i\sum_{\nu=0}^3\gamma_\nu(p_\nu+2\pi n_\nu)\right]^{-1}.
\tag{4}
\]

At a coordinate with both numerator and denominator zero the quotient is one;
the other images in that coordinate have weight zero. At \(\mu=0,p=0\),
the Dirac operator itself is defined by its continuous value zero. The actual
flat thermal grid avoids this point.

Parseval applied to the exponential on a unit interval gives, for every real
one-dimensional momentum,

\[
\sum_{n\in\mathbb Z}
\left[\frac{2\sin(p/2)}{p+2\pi n}\right]^2=1.
\tag{5}
\]

Taking the product proves that all weights in (4) are nonnegative and sum to
one. The matrix inverse has norm
\((\mu^2+|p+2\pi n|^2)^{-1/2}\), since the Clifford relations give a scalar
square. For real nonzero \(p\) the sum converges absolutely, bounded by
\((\mu^2+|p|^2)^{-1/2}\). Images away from zero converge uniformly near
zero. This justifies every rearrangement below. Section 5 gives invertibility
of the resulting matrix in an explicit signed mass window.

For each alias and image the exact filter identity is

\[
u_3\!\left(\frac{p+2\pi\ell}{3}\right)^2
\prod_{\nu=0}^3
\left[
\frac{2\sin((p_\nu+2\pi\ell_\nu)/6)}
{(p_\nu+2\pi\ell_\nu)/3+2\pi n_\nu}
\right]^2
=
\prod_{\nu=0}^3
\left[
\frac{2\sin(p_\nu/2)}{p_\nu+2\pi(\ell_\nu+3n_\nu)}
\right]^2.
\tag{6}
\]

Signs from integer shifts disappear upon squaring. The residue and quotient
pair \((\ell,n)\) parametrizes every vector in \(\mathbb Z^4\) exactly once.
The inverse continuum Dirac operator supplies a factor three:

\[
\left[\mu+i\gamma\cdot\frac{p+2\pi(\ell+3n)}3\right]^{-1}
=3\left[3\mu+i\gamma\cdot(p+2\pi(\ell+3n))\right]^{-1}.
\]

Here \(\gamma\cdot p\) means the same displayed Clifford contraction as in
(4), with its spinor indices unchanged. Substitution into (2), including the
constant, gives

\[
\frac1{3a}+\frac13\frac1{2a}=\frac1{2a},
\qquad
3\left[a-a^2Q(D_{\mu,z}+aQ^TQ)^{-1}Q^T\right]
=D_{3\mu,z}.
\tag{7}
\]

After all `j` substeps the exact output is \(D_{3^j\mu,z}\).
This is a two-parameter invariant family for the free map, wherever its
operators and fluctuation inverses lie in the stated domain. In particular
\(D_{0,z}\) is fixed. The construction does not replace the original Wilson
operator: its complete difference from this reference is retained below.

## 3. Actual mass and kinetic coefficients

At zero momentum all nonzero images in (4) vanish. Differentiating the full
symbol at zero gives

\[
D_{\mu,z}(0)=\frac{z\mu}{1+z\mu/(2a)},
\qquad
\frac{\partial D_{\mu,z}}{\partial p_\nu}(0)
=\frac{z}{[1+z\mu/(2a)]^2}\,i\gamma_\nu.
\tag{8}
\]

The derivative of every nonzero image weight vanishes at zero; its covariance
is regular there. The zero image weight has value one and zero first
derivative. Thus (8) includes the entire image sum.

More generally, suppose the current analytic symbol has the scalar mass
coefficient \(D_k(0)=m\), and
\(\partial_{p_\nu}D_k(0)=z\,i\gamma_\nu\). For this paragraph `m` and `z`
are the directly extracted lattice coefficients. Differentiating the complete
finite alias formula, and then extending continuously to mass zero, yields

\[
D_{k-j}(0)=\frac{3^j m}{1+(3^j-1)m/(2a)},
\tag{9}
\]

\[
\frac{\partial D_{k-j}}{\partial p_\nu}(0)
=\frac{z}{[1+(3^j-1)m/(2a)]^2}\,i\gamma_\nu.
\tag{10}
\]

These formulas require the remaining alias covariances to be regular; this
holds for the Wilson input in note 15's admitted signed mass interval and for
the reference family in Section 5. They make no assertion at a pole of the
displayed denominators.

For one substep the entire nonlinear errors are

\[
\frac{3am}{a+m}-3m=-\frac{3m^2}{a+m},
\qquad
\frac{a^2z}{(a+m)^2}-z
=-\frac{zm(2a+m)}{(a+m)^2}.
\tag{11}
\]

For `j` substeps the entire mass error is

\[
\frac{3^jm}{1+(3^j-1)m/(2a)}-3^jm
=-\frac{3^j(3^j-1)m^2}{2a+(3^j-1)m}.
\tag{12}
\]

There is no uncomputed Taylor remainder in (8)–(12). The continuum coordinate
in (4) obeys \(\mu\mapsto3^j\mu\); the lattice mass coefficient obeys (9).
Their equality at zero does not identify either one with an interacting
Ward-defined soft mass. That identification remains necessary for B08.

## 4. Contraction of every covariance remainder

The norm here is the supremum, over real momenta, of the full spinor operator
norm, with the adjoint colour identity included. Consider two current
covariances whose complete difference is bounded in this norm. Apply (2) to
both and subtract. The contact terms cancel and every alias remains, so

\[
\sup_p\left\|D_{k-1}(p)^{-1}-D_{3\mu,z}(p)^{-1}\right\|
\le\frac13\sup_p\left\|D_k(p)^{-1}-D_{\mu,z}(p)^{-1}\right\|.
\tag{13}
\]

By iteration the factor is exactly \(3^{-j}\). It is optimal in this norm:
a nonzero constant covariance difference attains equality. This is a theorem
for the full bounded covariance remainder, not a restriction to a finite
list of local operators.

We now verify that the critical Wilson input lies in that bounded affine
space. Use \(a=1,z=1,\mu=0\), and the exact Wilson symbol

\[
D_W(0;p)=\sum_\nu(1-\cos p_\nu)+i\sum_\nu\gamma_\nu\sin p_\nu.
\]

For \(p\ne0\), the Clifford relations give

\[
D_W(0;p)^\dagger D_W(0;p)
=2\sum_\nu(1-\cos p_\nu)
+2\sum_{\nu<\rho}(1-\cos p_\nu)(1-\cos p_\rho)
\ge\frac{4|p|^2}{\pi^2}.
\tag{14}
\]

The elementary exact inequalities on \([-\pi,\pi]\) are
\(1-\cos t\le t^2/2\),
\(|t-\sin t|\le|t|^3/6\), and
\(1-\cos t\ge2t^2/\pi^2\). Therefore the resolvent identity gives

\[
\left\|D_W(0;p)^{-1}-(i\gamma\cdot p)^{-1}\right\|
\le\frac{\pi}{2|p|}
\left(\frac12+\frac\pi6\right)|p|^2\frac1{|p|}
=\frac\pi4+\frac{\pi^2}{12}.
\tag{15}
\]

The zero-image weight in (4) is at least \(1-|p|^2/12\). This follows from
\(\sin t/t\ge1-t^2/6\) for \(|t|\le\pi/2\), followed by
\(1-\prod r_\nu\le\sum(1-r_\nu)\) for \(0\le r_\nu\le1\).
Every nonzero image has length at least \(|p|\). Consequently the difference
between the filtered continuum sum and its zero-image continuum inverse is
bounded by

\[
\frac{2}{|p|}\frac{|p|^2}{12}
\le\frac\pi3,
\qquad |p|\le2\pi.
\tag{16}
\]

Combining (15), (16), and the contact gives the full bound

\[
\sup_{p\ne0}\left\|D_W(0;p)^{-1}-D_{0,1}(p)^{-1}\right\|
\le\frac12+\frac{7\pi+\pi^2}{12}.
\tag{17}
\]

The difference extends boundedly to zero. For `j` substeps its bound is
\(3^{-j}[1/2+(7\pi+\pi^2)/12]\). The real parts of the Wilson covariances
are nonnegative. Equation (3) thus gives
\(\|D_{k-j}\|\le3\) for \(j\ge1\), while
\(\|D_{0,1}\|\le2\). The inverse identity, retaining both full operators,
then gives the explicit Dirac-operator convergence

\[
\sup_p\|D_{k-j}(p)-D_{0,1}(p)\|
\le6\,3^{-j}\left[\frac12+\frac{7\pi+\pi^2}{12}\right].
\tag{18}
\]

This real-momentum norm does not establish exponential spatial decay of the
remainder. In particular, a difference of massless covariances need not extend
holomorphically through all their distinct complex dispersion surfaces.
An analytic spatial norm for the full interacting W4/W5 class remains open.

## 5. Explicit signed mass window and fluctuation gap

First take \(a=1\), \(1/2\le z\le2\), and \(\mu=0\). The continuum sum
in (4) is anti-Hermitian, while its contact is \(1/2\). Thus

\[
\operatorname{Re}D_{0,z}(p)
=\frac12D_{0,z}(p)^\dagger D_{0,z}(p),
\qquad
\|D_{0,z}(p)^{-1}\|\le\frac12+\frac1{z|p|}.
\]

It follows for every real momentum that

\[
\operatorname{Re}D_{0,z}(p)
\ge\frac{z^2|p|^2}{2(1+\pi z)^2}
\ge\frac{|p|^2}{2(2+\pi)^2}
\ge\frac{\sum_\nu|e^{ip_\nu}-1|^2}{2(2+\pi)^2}.
\tag{19}
\]

Use note 15's ratio-three Poincaré inequality, whose flat-field case is
\(\|\psi\|^2\le\|Q\psi\|^2+27\sum_\nu\|(T_\nu-1)\psi\|^2\).
The same thermal signs enter both operators. Equation (19) gives

\[
\operatorname{Re}(D_{0,z}+Q^TQ)
\ge\frac1{54(2+\pi)^2}.
\tag{20}
\]

Here is an explicit perturbation estimate on both signs of the real mass:

\[
|\mu|\le\frac1{128}
\quad\Longrightarrow\quad
\sup_p\|D_{\mu,z}(p)-D_{0,z}(p)\|\le512|\mu|.
\tag{21}
\]

To prove it, split the real momentum domain at \(|p|=1/4\). On the smaller
ball the zero-image weight is at least \(191/192\), and the remaining
continuum covariance has norm at most \((1-191/192)/\pi\). Factor out the
principal inverse \((\mu+i\gamma\cdot p)^{-1}\) before taking the inverse
of (4). The relative perturbation has norm at most

\[
\frac{33}{128}\left(1+\frac1{576}\right)\frac{192}{191}
=\frac{6347}{24448}<\frac12.
\tag{22}
\]

Indeed \((\mu^2+|p|^2)^{1/2}\le33/128\), \(z/2\le1\), and
\(\pi>3\). The Neumann bound therefore gives

\[
\|D_{\mu,z}(p)\|
\le\frac{2z}{191/192}(\mu^2+|p|^2)^{1/2},
\qquad
\left\|\frac{\partial D_{\mu,z}}{\partial\mu}(p)\right\|
\le8\left(\frac{192}{191}\right)^2<9.
\tag{23}
\]

For the derivative use the inverse identity and
\(\|\partial_\mu D_{\mu,z}^{-1}\|\le[z(\mu^2+|p|^2)]^{-1}\).
At zero momentum (8) supplies the regular extension.

On \(|p|\ge1/4\), every image has length at least \(|p|\), hence

\[
\operatorname{Re}D_{\mu,z}(p)^{-1}
\ge\frac12-\frac{|\mu|}{z|p|^2}\ge\frac14,
\quad \|D_{\mu,z}\|\le4,
\quad \|\partial_\mu D_{\mu,z}^{-1}\|\le32.
\]

Thus \(\|\partial_\mu D_{\mu,z}\|\le4^2\,32=512\), proving (21)
by integration along the real mass interval. Combining (20) and (21) yields

\[
\boxed{
|\mu|\le\frac1{55296(2+\pi)^2},\quad\frac12\le z\le2
\quad\Longrightarrow\quad
\operatorname{Re}(D_{\mu,z}+Q^TQ)
\ge\frac1{108(2+\pi)^2}.}
\tag{24}
\]

This bound is independent of volume and the number of substeps, provided the
current mass coordinate lies in the stated window. Since that coordinate
evolves exactly as \(3^j\mu\), a nonzero initial mass must satisfy the window
at every requested step; the free critical orbit \(\mu=0\) does so exactly.
No interacting additive mass correction is included in this assertion.

There is also a direct uniform gap along the exact critical Wilson orbit,
without replacing that orbit by its fixed family. Equation (14) and (3) give,
for \(j\ge1\),

\[
\operatorname{Re}D_{k-j}(p)^{-1}\ge\frac13,
\qquad
\|D_{k-j}(p)^{-1}\|\le\frac12+\frac\pi{2|p|}.
\]

For any invertible matrix, the exact identity
\(\operatorname{Re}D=D^\dagger(\operatorname{Re}D^{-1})D\) therefore gives

\[
\operatorname{Re}D_{k-j}(p)
\ge\frac{4|p|^2}{3(|p|+\pi)^2}
\ge\frac{4|p|^2}{27\pi^2},
\qquad
\operatorname{Re}(D_{k-j}+Q^TQ)\ge\frac4{729\pi^2}.
\tag{25}
\]

The bare step has note 15's stronger bound \(1/54\). Consequently every
substep of this entire flat critical Wilson orbit has an explicit positive
fluctuation gap. No unbounded loss in `j` occurs in (25).

## 6. Exact axial law, with the whole Wilson defect retained

The anticommutator means the sum of the two operator products. At \(\mu=0\)
each continuum Dirac inverse in (4) anticommutes with note 15's \(\gamma_5\).
Its contact is the only contribution, so

\[
D_{0,z}^{-1}\gamma_5+\gamma_5D_{0,z}^{-1}=a^{-1}\gamma_5,
\]

\[
D_{0,z}\gamma_5+\gamma_5D_{0,z}
=a^{-1}D_{0,z}\gamma_5D_{0,z}.
\tag{26}
\]

This identity holds for the reference; it is not imposed on the original
Wilson action. For the exact Wilson orbit take \(a=1\). At each fine momentum
its inverse anticommutator is exactly

\[
D_W(0;p)^{-1}\gamma_5+\gamma_5D_W(0;p)^{-1}
=
\frac{2\sum_\nu(1-\cos p_\nu)}
{[\sum_\nu(1-\cos p_\nu)]^2+\sum_\nu\sin^2p_\nu}\,\gamma_5.
\tag{27}
\]

By (14), the scalar quotient in (27) lies in \([0,1]\). Insert (27) into
every alias of (3), retaining the finite contact sum. Subtract the contact
required by (26), and multiply by the actual output Dirac operator on both
sides. The exact result is

\[
\begin{split}
&D_{k-j}\gamma_5+\gamma_5D_{k-j}-D_{k-j}\gamma_5D_{k-j}\\
&=3^{-j}D_{k-j}
\left\{
\sum_{\ell\in(\mathbb Z/3^j)^4}
u_{3^j}(p_\ell)^2
\frac{2\sum_\nu(1-\cos (p_\ell)_\nu)}
{[\sum_\nu(1-\cos (p_\ell)_\nu)]^2+\sum_\nu\sin^2(p_\ell)_\nu}
-1\right\}\gamma_5D_{k-j},
\end{split}
\tag{28}
\]

where, as in note 15, \(p_\ell=(p+2\pi\ell)/3^j\). Every image is present.
Since \(\|D_{k-j}\|\le3\) for \(j\ge1\), the complete defect satisfies

\[
\sup_p\|D_{k-j}\gamma_5+\gamma_5D_{k-j}-D_{k-j}\gamma_5D_{k-j}\|
\le9\,3^{-j}.
\tag{29}
\]

This is free axial defect transport, not supersymmetry restoration and not a
proof of the full interacting axial/breaking-law clause of C15.

## 7. Boundary of the result

Proved here: the exact full-alias free family, complete real-momentum remainder
contraction, exact mass and kinetic maps, uniform free fluctuation gaps including
a signed reference-mass window, and the complete free axial identity/defect.
The separate review also proves uniform holomorphic dependence on the mass
parameter; it does not assert a complex-momentum strip for a covariance.

The following still require proof before W4, C15, C16 or B08 can be called
complete: a gauge-covariant extension on the actual October small-field set;
the spatial analytic norm needed by the entire interacting class; the generated
fermion interaction and source estimates; the additive interacting mass
recursion and its physical renormalization condition. C14 and final physical
normalization remain independent gates. No score change is requested.

[note15]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md
[bw]: https://arxiv.org/abs/hep-lat/9510026
