# Exact Wilson kinetic characters and physical polynomial witnesses

28 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/scope_review`.
Original Wilson–Majorana B08, Issue 149, task `cliff40-15`, PR 166.
Input: `f368a97fba6afa57ba472e898fe71144a4a1aa5d`.

This is an analytic supplier for physical test vectors. It retains the
original gauge convolution, every spatial link and the complete canonical
Fock space. It does not identify kinetic eigenvectors with interacting
transfer eigenvectors or prove a strict physical Wronskian by itself.
No primary finite-check count or score increment is assigned here.

## 1. Original normalization and exact one-link eigenvalues

The [complete source transfer theorem, section 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md)
uses normalized Haar measure and

\[
K(U,V)=\prod_{\ell\ \mathrm{spatial}}
\exp\!\left[-\beta+\frac\beta2
\operatorname{tr}_{\mathbf2}(U_\ell^{-1}V_\ell)\right],
\qquad\beta>0.
\]

There are exactly \(3N^3\) spatial links. K acts as the identity on
the complete Fock fiber. Its original one-link eigenvalue is retained
below, including the factor \(e^{-\beta}\). This agrees with the
highest-weight convention in the [earlier kinetic strictness attempt,
section 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_signal/determinant/strictness_attempt.md).

Use spin \(j=0,\tfrac12,1,\ldots\), so the representation dimension
is \(2j+1\); the earlier highest-weight label is \(2j\).
Its character is denoted \(\chi_j\). On a conjugacy class with
eigenvalues \(e^{i\theta},e^{-i\theta}\),

\[
\chi_j(U)=\frac{\sin((2j+1)\theta)}{\sin\theta},
\qquad
\int f(U)\,dU=\frac2\pi\int_0^\pi
f(\theta)\sin^2\theta\,d\theta
\]

for a class function. The values at the endpoints are their continuous
limits. Use the same positive entire Bessel series as the pinned attempt:

\[
I_n(\beta)=\sum_{r=0}^{\infty}
\frac{(\beta/2)^{n+2r}}{r!(n+r)!},\qquad n=0,1,2,\ldots.
\]

Expanding the exponential on the unit circle and collecting its Fourier
coefficient proves
\(I_n(\beta)=\pi^{-1}\int_0^\pi e^{\beta\cos\theta}
\cos(n\theta)\,d\theta\). The absolutely convergent series justifies
that calculation. Direct comparison of series coefficients also gives

\[
I_n-I_{n+2}=\frac{2(n+1)}\beta I_{n+1}.
\]

Central convolution acts as a scalar on each matrix coefficient of
the spin-j representation. Its scalar is its character coefficient
divided by the dimension. The preceding formulas give exactly

\[
\begin{aligned}
\frac1{2j+1}\int
e^{-\beta+\beta\operatorname{tr}_{\mathbf2}U/2}\chi_j(U)\,dU
&=\frac{e^{-\beta}}{2j+1}(I_{2j}-I_{2j+2})\\
&=\boxed{\frac{2e^{-\beta}}\beta I_{2j+1}(\beta)}.
\end{aligned}
\tag{1}
\]

In particular the trivial-sector eigenvalue is
\(2e^{-\beta}I_1(\beta)/\beta\). The requested normalized
eigenvalue means the ratio to this scalar:

\[
\boxed{k_j(\beta)=\frac{I_{2j+1}(\beta)}{I_1(\beta)}}.
\tag{2}
\]

Equation (2) is a ratio notation only. No physical kernel or partition
is rescaled in this note. Every original eigenvalue in (1) is strictly
positive. The normalized values satisfy \(k_0=1\) and
\(0<k_j<1\) for \(j>0\): the normalized character divided by its
dimension has absolute value at most one, with strict inequality on an
open set of positive Wilson measure for every nontrivial representation.

## 2. Two-sided adjacent ratios, without an asymptotic substitution

The positive series gives, term by term,

\[
0<\frac{I_{n+1}}{I_n}\le\frac\beta{2(n+1)}.
\]

The recurrence above gives

\[
\frac{I_{n+1}}{I_n}
=\frac\beta{2(n+1)+\beta I_{n+2}/I_{n+1}}.
\]

Applying the upper bound at the next index proves, for every
\(n\ge0\) and every positive \(\beta\),

\[
\boxed{
\frac\beta{2(n+1)+\beta^2/[2(n+2)]}
\le\frac{I_{n+1}(\beta)}{I_n(\beta)}
\le\frac\beta{2(n+1)}.}
\tag{3}
\]

Thus the neighboring half-spin ratio obeys

\[
\boxed{
\frac\beta{\,4j+4+\beta^2/(4j+6)\,}
\le\frac{k_{j+1/2}}{k_j}
\le\frac\beta{4j+4}.}
\tag{4}
\]

Multiplying the two consecutive applications gives the requested
unit-spin ratio:

\[
\boxed{
\frac{\beta^2}
{[4j+4+\beta^2/(4j+6)]
 [4j+6+\beta^2/(4j+8)]}
\le\frac{k_{j+1}}{k_j}
\le\frac{\beta^2}{4(2j+2)(2j+3)}.}
\tag{5}
\]

Every factor in these inequalities is explicit. No limit in volume or
coupling is interchanged with the representation label.

## 3. Exact gauge-invariant plaquette-character eigenvectors

Take one original elementary spatial plaquette with four distinct links,
which is available for \(N\ge3\), and retain its ordered holonomy
\(U_p\). Let \(|0\rangle\) be the complete canonical Fock vacuum,
with all \(6N^3\) original complex fermion modes present. It is invariant
under the original site gauge action; it is not asserted to be an
interacting ground state. The section

\[
\chi_j(U_p)|0\rangle
\tag{6}
\]

is physical: the plaquette transforms by conjugation at its base and
the character is invariant. All other links and all other Fock states
remain in the Hilbert space and in every physical operator.

Products of independent Haar links have Haar distribution. Character
orthogonality therefore gives the exact full-space inner products

\[
\int dU\,\overline{\chi_j(U_p)}\chi_{j'}(U_p)
\langle0|0\rangle=\delta_{jj'}.
\tag{7}
\]

For each of the four plaquette links, (6) is a matrix coefficient of
the same spin-j representation; an inverse link uses its dual, with the
same convolution eigenvalue. Every other link carries the constant
function. Consequently its eigenvalue under the actual full K is

\[
\boxed{
\left[\frac{2e^{-\beta}I_1(\beta)}\beta\right]^{3N^3}
k_j(\beta)^4.}
\tag{8}
\]

For the unit-spin transition, the ratio of the lower-spin eigenvalue
to the higher-spin eigenvalue is therefore bounded below by

\[
\boxed{
\left(\frac{k_j}{k_{j+1}}\right)^4
\ge\left[\frac{4(2j+2)(2j+3)}{\beta^2}\right]^4
\ge\left[\frac{4(j+1)}\beta\right]^8.}
\tag{9}
\]

The last explicit expression is unbounded as j increases at fixed
positive beta. The forward ratio tends to zero by (5). For the half-spin
transition the corresponding lower bound is
\([4(j+1)/\beta]^4\). These statements concern the same full physical
space at one fixed original parameter, not a replacement ensemble.

The exact character products also exhibit nonzero physical kinetic
matrix elements of ordinary invariant test multiplications:

\[
\chi_{1/2}\chi_j=\chi_{j+1/2}+\chi_{j-1/2}
\quad(j\ge1/2),\qquad \chi_{1/2}\chi_0=\chi_{1/2},
\]

\[
\begin{aligned}
\chi_1\chi_j&=\chi_{j+1}+\chi_j+\chi_{j-1}\quad(j\ge1),\\
\chi_1\chi_{1/2}&=\chi_{3/2}+\chi_{1/2},\qquad
\chi_1\chi_0=\chi_1.
\end{aligned}
\tag{10}
\]

Together with (7), each displayed coupling coefficient is exactly one.
These are complete character identities, not discarded-field expansions.

## 4. Physical one-fermion derivative witnesses and exact norms

Use the original skew derivatives generated by
\(T_a=-i\sigma_a/2\), as in the [physical faithfulness theorem,
sections 2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_local_current_control_20261128/normalization/inputs/full_physical_chi_faithfulness.md).
Choose the outgoing base edge e of the plaquette in direction i.
The vector \(L_e^a\chi_j(U_p)\) transforms in the adjoint frame at
that base site. Contracting it with the canonical one-particle fiber
gives the physical section

\[
\sum_a (L_e^a\chi_j(U_p))\,c^\dagger_{x,a,\alpha}|0\rangle.
\tag{11}
\]

The original two canonical spinor labels \(\alpha\) remain open.
Equivariance follows directly from that of the derivative vector and
the adjoint one-particle fiber; the complete Fock vacuum is invariant.
The section is a test state in the complete Fock space, not a change of
fermion content or of the Majorana source dictionary.

Central convolution commutes with both left and right Haar derivatives.
It follows that (11) has the same exact K eigenvalue (8). The generator
normalization gives the full spin-j Casimir identity

\[
-\sum_a(L_e^a)^2\chi_j(U_p)=j(j+1)\chi_j(U_p).
\]

Haar integration by parts and (7) prove

\[
\sum_a\int
\overline{L_e^a\chi_j(U_p)}L_e^a\chi_{j'}(U_p)\,dU
=j(j+1)\delta_{jj'}.
\tag{12}
\]

The canonical anticommutation relation makes the spinor norm matrix of
(11) exactly \(j(j+1)I_2\). Thus for every \(j>0\), division by
\(\sqrt{j(j+1)}\) gives an orthonormal pair of physical one-fermion
witnesses. At j=0 the derivative state is zero and is not normalized.

The original incoming bond b in direction i does not occur in this
based plaquette, so \(R_b^a\chi_j(U_p)=0\). Therefore its actual
\(D_i^a=L_e^a+R_b^a\) agrees with the derivative in (11). At the
base, the two plaquette directions give opposite derivative vectors;
the other spatial direction gives zero. This retains the original
based color frames.

For an additional exact witness, use the physical test multiplication
whose creation coefficient is \(L_e^a\chi_{1/2}(U_p)\).
Between the vacuum state (6) and the normalized derivative state (11)
of spin \(j+1/2\), its matrix element is

\[
\boxed{\frac12\sqrt{\frac{2j+3}{2j+1}}\,I_2.}
\tag{13}
\]

For target spin \(j-1/2\) and \(j>1/2\), it is
\(-\tfrac12\sqrt{(2j-1)/(2j+1)}I_2\). At \(j=1/2\) the
spin-zero derivative state is zero. To calculate these coefficients,
integrate the Casimir product rule against the third character. The
unnormalized upward coefficient is exactly

\[
\frac12\left[(j+\tfrac12)(j+\tfrac32)
+\frac34-j(j+1)\right]=\frac{2j+3}{4},
\]

and the downward coefficient is \((1-2j)/4\). Equation (12) gives
the normalizations in (13). The character integral is exactly one by
(10), with every other coefficient zero. In particular the upward
coefficient in (13) is at least one half.

This test multiplication is not identified with the full clover/coherent
marked current. Such an identification would require its actual complete
source factors and possible cancellations to be calculated.

## 5. Exact finite physical polynomial preimages

Fix any finite degree bound in each link and its inverse, and tensor
the entire resulting polynomial space with the complete finite Fock
fiber. This space is finite dimensional. It is invariant under K:
in its full Haar integral set \(V_\ell=U_\ell Z_\ell\).
Every polynomial in V and its inverse then has the same bounded degree
in U and its inverse; integrating its Z coefficients leaves a polynomial
of that degree. No expansion of the kernel is terminated.

All exact convolution eigenvalues (1) are strictly positive, so K is
injective on the full Hilbert space and hence on this invariant finite
polynomial space. The finite linear map is consequently onto. Every
finite-polynomial full-Fock section has a unique exact polynomial
preimage in that space.

Real site gauge transformations preserve those link-degree bounds and
commute with K. If the given polynomial section is physical, applying
any gauge transformation to its preimage gives another preimage of the
same section. Injectivity makes the two preimages equal. Thus the
preimage is physical. This constructs individual test states; it neither
changes K nor restricts the physical measure, spectrum or source family.

## 6. Holomorphic continuation of the resulting physical vectors

For an SL(2,C) link, its inverse is its polynomial adjugate. The kernel
in section 1 is therefore holomorphic in every complexified U link.
On a compact set of complex link arguments its absolute value is
bounded by

\[
\exp\!\left[-3\beta N^3+
\beta\sum_{\ell\ \mathrm{spatial}}\|U_\ell^{-1}\|\right].
\tag{14}
\]

Indeed the real integration link has norm one and
\(|\operatorname{tr}(U_\ell^{-1}V_\ell)|
\le2\|U_\ell^{-1}\|\). The same compact-set domination applies
to every complex derivative of the kernel. Thus K sends every
integrable complete Fock-valued section to a holomorphic section on
the complexified link group. Square-integrable sections are integrable
because the full product Haar measure is normalized and the Fock
fiber is finite dimensional.

For the useful homogeneous family, set every direction-one spatial link
to \(\operatorname{diag}(z,z^{-1})\), leaving all other links equal
to the identity. On \(0<a\le|z|\le b\), a sharper direct bound is

\[
\boxed{
|K(U(z),V)|\le
\exp\!\left[\beta N^3
\left(\frac{b+a^{-1}}2-1\right)\right].}
\tag{15}
\]

Each direction-one link gives the displayed one-link factor; the other
\(2N^3\) factors are at most one. Consequently K applied to any
integrable section is holomorphic in z on the punctured complex plane.
A nonzero finite pole there cannot occur in that resulting vector.

The distinction from a kernel inference is essential. An operator
identity on the physical Hilbert space may first be applied to an
actual physical test section. If its two resulting vector representatives
are smooth and equal in that Hilbert space, their difference vanishes
almost everywhere in full Haar measure and hence everywhere on the
real compact link manifold, which has full support. Only after that
step may their common vector value be restricted to a real analytic
one-variable family and continued holomorphically. Equality of arbitrary
unaveraged kernels does not follow and is not used.

Sections 5 and 6 are the bounded supplier needed by the prospective
physical pole argument. The earlier strictness attempt's warning is
unchanged: character ratios alone do not determine the transitions of
the interacting full marked current. That separate source calculation
and its distinct analytic review remain necessary.
