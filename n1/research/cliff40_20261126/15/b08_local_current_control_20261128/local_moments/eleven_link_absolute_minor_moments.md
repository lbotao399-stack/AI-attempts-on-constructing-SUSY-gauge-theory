# Eleven-link inverse moments in every original absolute-minor law

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Distinct analytic reviewer: `/root/scope_review`.
Input: `201720ebb3bd51c92b7aa53740ef96082a27a7e5`, PR166, Issue149.

This note strengthens the local supplier needed by the complete current
theorem. It uses the original Wilson action, compact links, charge matrix,
coordinate Pfaffian minors and all four spinors. Every absolute-minor law
retains its exact polynomial weight. No physical mode or interaction is
removed. The eleven-edge form below is only a comparison inequality inside
the full original kinetic form.

## 1. Degree four and an improved conditional density

The [original coordinate-minor proof, section 4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/sources/compact_ward_root.md)
gives degree at most four in the four fundamental quaternion coordinates of
each separate link, for every original coordinate Pfaffian minor. The two
oriented Majorana hops combine into a rank-two spin factor. Each of its two
color Grassmann exponentials reduces to a function affine in the adjoint
rotation, using its determinant one and its cofactor identities. Their
product is quadratic in the adjoint rotation and quartic in the quaternion.
Coefficient extraction retains this degree bound through all kernels.

The mass is arbitrary here provided the absolute polynomial integral is
nonzero. The statement includes negative mass and complex minor values.
Let `p(U)` be one such original minor with the exterior links fixed, as in
the [earlier density proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/201720ebb3bd51c92b7aa53740ef96082a27a7e5/n1/research/stage35_followup_20261124/sources/conditional_density_and_full_sources.md).
The exact conditional density proportional to
`|p(U)| exp[-S_W(U)/g^2]` is bounded relative to normalized Haar by

\[
\boxed{
\frac{e\pi^2\,1995^3}{4096}
\left(1+\frac{48\sqrt3}{g^2}\right)^3.}
\tag{1}
\]

The earlier symbol `M(g)` is not redefined. Formula (1) is a sharper explicit
replacement bound, proved below. It has no mass, volume, exterior-field or
coordinate-minor degree factor.

At an arbitrary chosen link value `U_0`, use the same stereographic chart
and normalized Haar form as the input:

\[
U(z)=U_0\left[
\frac{1-|z|^2}{1+|z|^2}\mathbf1+
\frac{2i\,z\cdot\sigma}{1+|z|^2}\right],\qquad
dU=\frac4{\pi^2}(1+|z|^2)^{-3}\,d^3z.
\tag{2}
\]

Multiplying `p(U(z))` by `(1+|z|^2)^4` gives a polynomial of degree at most
eight in each coordinate. The tensor Legendre reproducing kernel through
degree eight therefore reproduces its value at zero. Its one-variable
absolute kernel bound is

\[
\begin{aligned}
\left|\sum_{j=0}^{8}\frac{2j+1}{2r}
 P_j(0)P_j(z/r)\right|
&\le\frac1{2r}
\left(1+\frac52+\frac{27}8+\frac{65}{16}
                  +\frac{595}{128}\right)\\
&=\frac{1995}{256r},\qquad |z|\le r.
\end{aligned}
\tag{3}
\]

Here `P_j` are the same Legendre polynomials used in the input; their odd
values at zero vanish, and `|P_j(x)|<=1` on `[-1,1]` follows from the input's
explicit integral formula. Taking the absolute value of the reproducing
identity, rather than assuming positivity of `p`, yields

\[
\int_{[-r,r]^3}(1+|z|^2)^4|p(U(z))|\,d^3z
\ge\left(\frac{256r}{1995}\right)^3|p(U_0)|.
\tag{4}
\]

One link belongs to six plaquettes and the original action obeys
`|S_W(U)-S_W(U_0)|<=24||U-U_0||`. Thus the unchanged choice

\[
r=\left(1+\frac{48\sqrt3}{g^2}\right)^{-1}
\tag{5}
\]

keeps the Boltzmann ratio above `e^(-1)` throughout this cube.
Since `1+|z|^2<=4`, equations (2)--(5) give

\[
\begin{aligned}
\int |p(U)|e^{-S_W(U)/g^2}\,dU
&\ge e^{-1}\frac4{\pi^2 4^7}
 \left(\frac{256r}{1995}\right)^3
 |p(U_0)|e^{-S_W(U_0)/g^2}\\
&=\frac{4096r^3}{e\pi^2\,1995^3}
 |p(U_0)|e^{-S_W(U_0)/g^2}.
\end{aligned}
\tag{6}
\]

This proves (1). An exterior with zero conditional normalization has zero
absolute-law marginal measure. No division is made there. Conditioning on
fewer links preserves (1) by the conditional-mixture identity. The joint
conditional density on any specified eleven links is consequently bounded
by the eleventh power of (1), without any independence assumption.

## 2. The local graph and its complete color form

At each chosen lattice site, use the eight spatial vertices with offsets
`(0,0,0)` through `(1,1,1)` at its time. Take the twelve positive edges of
that spatial cube, except for the edge from `(0,1,1)` to `(1,1,1)`.
There are eight vertices and eleven retained comparison edges. The graph
is connected, has diameter three, and has four chords outside each spanning
tree. A breadth-first tree from any one of its eight vertices has height at
most three. These are graph properties checked explicitly in the verifier.
The cube embeds at every site for `N>=3`, including odd periods.

On its complete three-dimensional real adjoint color field, the comparison
quadratic form is

\[
\frac12\sum_{\text{eleven comparison edges }(x,y)}
\left|\phi_x-\operatorname{Ad}U_{xy}\phi_y\right|^2.
\tag{7}
\]

In the rest of this note, `lambda_min` denotes the smallest eigenvalue of
this displayed eight-vertex form. This is not a new physical kinetic
operator. The four original spinors carry four copies of the same form,
and (7) is bounded by the full original `K=Re D_W(0)` form. The omitted
comparison edge, all other physical edges and the action remain present.

Under product Haar on these eleven links,

\[
\boxed{
\Pr_{\rm Haar}(\lambda_{\min}\le\epsilon)
\le\min\{1,(5184\epsilon)^3\}.}
\tag{8}
\]

To prove (8), take a real normalized lowest eigenvector when its eigenvalue
is at most `epsilon`. Choose a vertex of maximum vector norm. Its norm is
at least `1/sqrt(8)`. There are exactly eight possible choices of this root.
For each root choose the height-three breadth-first tree and make a change
of gauge coordinates setting its seven links to the identity. Under product
Haar, its four chord links are still independent Haar variables. The form
and the vertex norms are invariant under this change of coordinates.

The total squared edge error is at most `2 epsilon`. Along every tree path,
the vector differs from its root value by at most `sqrt(6 epsilon)`.
For each chord, transporting the root direction around the chord gives

\[
\left|(1-\operatorname{Ad}U)
\frac{\phi_{\rm root}}{|\phi_{\rm root}|}\right|
\le\sqrt8\left(\sqrt2+2\sqrt6\right)\sqrt\epsilon
=(4+8\sqrt3)\sqrt\epsilon
\le18\sqrt\epsilon.
\tag{9}
\]

The last inequality is exact: `sqrt(3)<=7/4` follows from `48<=49`.
No lower-root estimate or eigenvector-coordinate omission is needed.

Set the spherical net radius to `18 sqrt(epsilon)`. For
`epsilon<=1/5184`, this radius is at most `1/4`. A maximal separated net
on the unit two-sphere has at most sixteen divided by the square of this
radius points, by disjoint chordal-cap area. Replacing the root direction
by its net point enlarges allowed movement by at most a factor three.
For a fixed unit direction, the probability that an independent Haar
adjoint rotation moves it by at most three times the net radius is
nine quarters of the square of that radius. Four chords, the net and
the eight possible roots give

\[
\begin{aligned}
\Pr_{\rm Haar}(\lambda_{\min}\le\epsilon)
&\le8\,\frac{16}{(18\sqrt\epsilon)^2}
 \left[\frac94(18\sqrt\epsilon)^2\right]^4\\
&=\frac{6561}{2}\,18^6\epsilon^3
\le5184^3\epsilon^3.
\end{aligned}
\tag{10}
\]

The last inequality is `6561<=8192`, since `5184=16·18^2`.
For larger epsilon the probability bound one proves (8).
In particular the zero-eigenvalue set has Haar measure zero.

## 3. Exact inverse moments, also for signed masses

Integrating (8), splitting the inverse-eigenvalue tail at `5184`, gives
for every real `0<j<3`

\[
\begin{aligned}
\int\lambda_{\min}^{-j}\,dU
&\le 5184^j+
 j5184^3\int_{5184}^{\infty}x^{j-4}\,dx\\
&=\frac3{3-j}\,5184^j.
\end{aligned}
\tag{11}
\]

Apply (1) successively to the eleven physical links. Under every original
absolute coordinate-minor law of nonzero normalization, even conditional
on the entire exterior, this proves

\[
\boxed{
\int\lambda_{\min}^{-j}\,d\mu_{|p|}
\le
\left[\frac{e\pi^2\,1995^3}{4096}
 \left(1+\frac{48\sqrt3}{g^2}\right)^3\right]^{11}
\frac3{3-j}\,5184^j,\qquad 0<j<3.}
\tag{12}
\]

Here `mu_|p|` is the original normalized absolute-minor law, not a new
physical measure; its polynomial `p` was fixed before conditioning. The
signed original partition is not replaced by this notation. Returning to
a signed physical expectation requires its actual absolute-to-signed ratio.
The companion current theorem supplies that ratio on its stated negative
interval using the already proved original rarity bound.

For a full four-spinor lattice field, (7) also gives the local evaluation
inequality

\[
|\psi(x)|^2
\le\lambda_{\min}^{-1}
\langle\psi,K\psi\rangle.
\tag{13}
\]

The field on the right is the full original field. This follows by bounding
the value at the chosen site by the full eight-vertex squared norm, then
using the smallest-eigenvalue inequality and retaining the other nonnegative
edges in the complete kinetic form. It holds away from the null set in (8),
and inverse moments treat that set by monotone limits.

For `q` complete current insertions, use one such graph at each insertion.
The graphs can overlap. Convexity, the uniform conditional estimate and
`144·5184=746496` give, for `1<=j<3`,

\[
\boxed{
\int\left(144\sum_{i=1}^{q}\lambda_{\min,i}^{-1}\right)^j
 d\mu_{|p|}
\le
\left[\frac{e\pi^2\,1995^3}{4096}
 \left(1+\frac{48\sqrt3}{g^2}\right)^3\right]^{11}
\frac3{3-j}(746496q)^j.}
\tag{14}
\]

No independence of the insertion graphs or their eigenvalues is used.
All local current rows and their actual physical prefactors remain in the
companion theorem. Formula (14) alone does not discard additional sources.

On `g_N^2=K_0/log N`, the complete density factor in (12)--(14) is exactly

\[
\left(\frac{e\pi^2\,1995^3}{4096}\right)^{11}
\left(1+\frac{48\sqrt3\log N}{K_0}\right)^{33}.
\tag{15}
\]

This replaces the earlier cube's much larger logarithmic power for this
two-moment local-current application. It does not prove a Ward determinant
lower bound, actual tuned-mass inclusion, or complete renormalized composite
control. No scoring change is claimed.

## 4. Verification boundary

The adjacent exact verifier checks all graph roots and chord counts, the
complete Legendre reproducing space, all stereographic monomials through
quaternion degree four, the rational cap constants, and complete-color
coercivity and kernel fixtures. These are finite algebraic checks. The
Haar probability bound, conditional-mixture step and arbitrary-volume
conclusions are the analytic proof above. The original link-degree theorem
is explicitly imported at its immutable input; it is not inferred from a
finite sample. Distinct internal AI review is recorded separately.
