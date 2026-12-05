# An admissible smooth gauge weight with a positive gauge transfer kernel

Author: ChatGPT GPT-6 Astra Pro, root calculation; human operator Li Botao.
Date: 5 December 2026 (Asia/Shanghai). Task [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Input: `496b64b7c802cf87e13431a8b22630ea45a352a2`.

This is a **new regulator**, explicitly requested by the owner. It is not an
identity with the Wilson–Majorana measure and supplies no Wilson-route credit.
The fermion remains one complete adjoint Majorana field. The gauge-only
positivity proved below does not prove positivity after that field is coupled.

## 1. Exact gauge weight and admitted domain

Use the repository's compact SU(2) link variables, elementary oriented
plaquettes, and normalized Haar measure. The spatial directions are periodic;
time is periodic for links and antiperiodic for the gluino, with even temporal
extent at least two. Spatial extents are at least two. The fundamental trace
is the ordinary two-dimensional trace; no trace normalization is changed.
The dimensionless overlap operator is the donor's literal
`overlap = (1 + chir polarity(H))/2`.

For a single SU(2) matrix define the following explicit scalar function:

\[
f(U)=
\begin{cases}
\displaystyle\exp\!\left[-\frac1{1-240^2(2-\operatorname{Tr}U)}\right],
&240^2(2-\operatorname{Tr}U)<1,\\[3pt]
0,&240^2(2-\operatorname{Tr}U)\ge1.
\end{cases}
\]

Here \(2-\operatorname{Tr}U=\|1-U\|_{\rm op}^2\) exactly: the two
fundamental eigenvalues are \(e^{i\theta},e^{-i\theta}\), and both squared
singular values of \(1-U\) are \(2-2\cos\theta\). Thus \(f\) is real,
nonnegative, central, invariant under inversion, and smooth on the full group.
Every derivative at its support boundary is zero, by the ordinary smooth
extension of \(e^{-1/t}\) from \(t>0\) to zero for \(t\le0\).

Set, without a normalization division,

\[
w(U)=\int_{SU(2)} f(V)f(U^{-1}V)\,dV,
\qquad
W_\beta(U)=e^{(\beta/2)\operatorname{Tr}U}\,w(U),
\qquad \beta\ge0.
\]

The gauge density is \(\prod_p W_\beta(U_p)\), with each unoriented
plaquette counted once, as in the ordinary Wilson plaquette product. The
factor \(e^{(\beta/2)\operatorname{Tr}U_p}\) is the usual Wilson factor;
\(w\) is a declared additional factor, not a discarded determinant or an
undeclared change in normalization. The complete partition functional uses
this same product in numerator and denominator.

The functions \(w,W_\beta\) are smooth, central, inversion invariant, and
nonnegative. In particular,

\[
w(1)=\int f(V)^2\,dV>0.
\]

If the integrand for \(w(U)\) is nonzero, both
\(\|1-V\|<1/240\) and \(\|1-U^{-1}V\|<1/240\). Hence

\[
\begin{aligned}
\|1-U\|
&=\|V-U^{-1}V\|\\
&\le\|V-1\|+\|1-U^{-1}V\|<\frac1{120}.
\end{aligned}
\]

Therefore every field of nonzero gauge density satisfies the fundamental
plaquette cap \(\|1-U_p\|<1/120\); the closed support satisfies the
nonstrict cap. No additional choice of connected component, index, or
geometric topological charge is imposed.

For a traceless color matrix \(X\), exactly

\[
UXU^\dagger-X=(U-1)XU^\dagger+X(U^\dagger-1),
\]
\[
\|\operatorname{Ad}(U)-1\|_{\rm op}\le2\|U-1\|_{\rm op}.
\]

Thus the adjoint plaquette cap is at most \(1/60\). The existing source
transfer of `WilsonFrame.gap` gives, on the **entire closed support**,

\[
H^2\ge(1-30/60)1=\frac12\,1,\qquad\|H\|\le13.
\]

The real flat temporal seam changes neither a plaquette nor this estimate.
This applies to all admitted fields, not only fields close to a globally
trivial connection. Every spin, color and site component is retained.

Source: [the existing full-operator audit, sections 2–4](../november_majorana_transfer_20261201/adjoint_full_operator_audit.md),
which pins `YM/CF/Operator/Gap.lean`, `Lattice/Frame.lean`, and
`Lattice/Overlap.lean` at donor
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`.

## 2. Positive type is a proved group identity

For arbitrary \(U_1,\ldots,U_n\in SU(2)\) and complex coefficients,
left Haar invariance gives

\[
\begin{aligned}
w(U_i^{-1}U_j)
&=\int f(V)f(U_j^{-1}U_iV)\,dV\\
&=\int f(U_i^{-1}V)f(U_j^{-1}V)\,dV,\\
\sum_{i,j}\overline{c_i}c_j w(U_i^{-1}U_j)
&=\int\left|\sum_j c_j f(U_j^{-1}V)\right|^2dV\ge0.
\end{aligned}
\]

The fundamental character is positive type since

\[
\operatorname{Tr}(U_i^{-1}U_j)
=\sum_{a,b=1}^2\overline{(U_i)_{ab}}(U_j)_{ab}.
\]

Products of positive-type functions are positive type: tensor the displayed
Gram vectors. The nonnegative series

\[
e^{(\beta/2)\operatorname{Tr}U}
=\sum_{n=0}^\infty\frac{(\beta/2)^n}{n!}
 (\operatorname{Tr}U)^n
\]

converges uniformly on the compact group because \(|\operatorname{Tr}U|\le2\).
Each partial sum is positive type, as is its limit. Tensoring once more with
the first Gram representation proves that \(W_\beta\) is positive type.
This is an exact theorem for every \(\beta\ge0\); no truncated character
expansion or sampled matrix replaces it.

Equivalently, let \(\chi_j\) be the character of the spin-\(j\) irreducible
SU(2) representation and \(d_j=2j+1\). With the real coefficients
\(f_j=\int f(U)\chi_j(U)\,dU\), character orthogonality gives

\[
f(U)=\sum_j f_j\chi_j(U),\qquad
w(U)=\sum_j\frac{f_j^2}{d_j}\chi_j(U).
\]

All coefficients in the second expansion are nonnegative. Smoothness makes
these expansions converge absolutely after any fixed finite number of
derivatives. This is another proof of the same positive-type property.

## 3. Complete pure-gauge transfer statement

On one spatial slice use the Hilbert space of square-integrable functions of
all spatial links, with product normalized Haar measure. Let \(P\) be the
orthogonal projection obtained by averaging all site gauge transformations.
Let \(M\) multiply by the nonnegative square root of the product of spatial
plaquette factors \(W_\beta\). Let \(K\) have integral kernel

\[
K(U',U)=\prod_{e\ {
m spatial}}W_\beta(U'_eU_e^{-1}).
\]

These are definitions of operators for this proof, not extra physical fields.
The Gram identity in section 2, applied to each edge and integrated, gives
\(K\ge0\). It is bounded and trace class: its smooth kernel on the compact
product group has rapidly decaying Fourier coefficients, and its nonnegative
trace is the integral of its finite constant diagonal. \(M\) is bounded and
selfadjoint. Centrality of \(W_\beta\) gives \([P,K]=[P,M]=0\). Thus

\[
T=PMKMP,\qquad
\langle\Psi,T\Psi\rangle=\langle MP\Psi,KMP\Psi\rangle\ge0.
\]

Expanding \(\operatorname{Tr}(T^{N_0})\) inserts independent slice gauge
averages. The edge factor becomes

\[
W_\beta\!\left(h_xU'_eh_y^{-1}U_e^{-1}\right),
\]

which is precisely the temporal plaquette factor, with \(h_x,h_y\) the
actual temporal links. Each spatial plaquette factor is supplied by the two
adjacent square-root multipliers. Thus this is the full pure-gauge lattice
integral, including temporal holonomy; no temporal-holonomy constraint or
parity trace has been introduced. The ordinary trace and positivity of
\(T\) give the usual nonnegative reflected form for bounded gauge-invariant
positive-time multiplication words. This proves **gauge-sector** reflection
positivity for this new weight.

The overlap fermion couples distinct times through its exponentially local
kernel. The present \(T\) is not a transfer operator for that joint theory.
In particular, multiplying a gauge measure by a nonnegative Pfaffian does not
preserve its reflected quadratic forms as a general principle. The full
graded reflection-positivity supplier remains open.

## 4. Exact smooth Haar identity, with no hidden boundary distribution

The closed support lies strictly inside the larger open plaquette domain
\(\|1-U_p\|<1/100\). There the adjoint cap is less than \(1/50\), so
\(H^2>(1-30/50)1=(2/5)1\). The complete overlap operator and every coordinate-source Pfaffian-minor
coefficient are smooth on this open neighborhood of the closed support.
Coefficients with gauge-dependent smeared rows have this property when those
rows are smooth. Bounded measurable rows are allowed for the undifferentiated
integral but are not asserted to have gauge derivatives.

For a finite source polynomial coefficient \(P(U)\) with smooth gauge
coefficients as just specified, the product

\[
\left(\prod_pW_\beta(U_p)\right)P(U)
\]

extends smoothly by zero to the entire compact link group. This follows from
its support being contained in the indicated open spectral-gap domain and
from smoothness of the gauge weight itself. All fermionic zero modes are
allowed here: the coefficients are Pfaffian minors, not inverse-operator
expressions. A singular **physical** massless operator causes no singularity
in this polynomial.

Let \(\nabla_e\) be the left-invariant derivative on an actual link in any
fixed Lie-algebra direction. For any bounded smooth gauge test \(F\), Haar
invariance on the full compact group gives

\[
\begin{aligned}
0={}&\int\!\Bigg[
 (\nabla_eF)\prod_pW_\beta(U_p)\,P(U)\\
&\quad+F\sum_{p\ni e}(\nabla_e W_\beta(U_p))
       \prod_{q\ne p}W_\beta(U_q)\,P(U)\\
&\quad+F\prod_pW_\beta(U_p)\,\nabla_eP(U)
\Bigg]dU .
\end{aligned}
\]

Every derivative of the new factor \(w\) is retained in the middle line.
There is no division by \(w\), no dropped admissibility surface, and no
assumption that a logarithmic derivative stays bounded near that surface.
After the strictly positive finite-volume partition theorem in
[measure_and_chiral.md](measure_and_chiral.md), the same equality may be
normalized by that single partition functional.

## 5. Necessary regularity qualification

This construction deliberately uses a smooth compact-support weight. It
cannot also be real analytic in a neighborhood of the identity while being
positive type and vanishing on an open set. The exact extra analyticity
assumption and its consequence are in Creutz,
[hep-lat/0409017v2, pages 2–4](https://arxiv.org/pdf/hep-lat/0409017).
That paper's obstruction does not prohibit the smooth convolution above;
it prohibits importing its properties together with analyticity.

Therefore analytic gauge-weight estimates in a Wilson or donor RG proof
cannot be imported without a new argument. Every finite-order gauge
derivative exists here, and the *fermion operator* has a uniform holomorphic
link neighborhood on the support, as proved in
[marked_locality.md](marked_locality.md). Those two assertions do not make
the compact-support gauge weight analytic. The regulator's interacting
continuum universality and joint reflection positivity are unproved.
