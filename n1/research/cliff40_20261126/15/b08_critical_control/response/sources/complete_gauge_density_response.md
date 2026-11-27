# Local gauge changes of the complete canonical density and source map

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Scientific parent: `7dba9ad120ce6151420eb2d4e7b653d873c5bbac`, PR166.

## Result and physical scope

For the original canonical Wilson density, a physical-scale change of
a finite set of spatial links has an explicit relative operator bound
with no factor from the ambient spatial volume. The scalar determinant,
number-conserving response and complete pairing response are retained.
The complete source map also has an explicit first gauge derivative,
including its polar factor and any changing physical coefficient rows.

The comparison is of the entire one-slice density on all six canonical
modes at every spatial site. It is not an inequality for an arbitrary
noncommuting product of differently changed slice densities. Its use
in the physical thermal integral must retain that product and its
kinetic factors. No determinant lower margin or B08 trajectory follows
from this lemma alone.

## 1. Complete density derivative

Use the canonical `B_m`, `A_can`, `F_m^can`, `E`, `G`, and polar `U`
of the [full local-source theorem](sources/local_mass_sources.md):

\[
F_m^{\rm can}=EGE^\dagger,\qquad
E=e^{-c^TA_{\rm can}c/2},\qquad
G=\det B_m\,\Gamma(B_m^{-1}),\qquad
U=(F_m^{\rm can})^{-1/2}EG^{1/2}.
\tag{1}
\]

The last matrix is unitary on the complete Fock space. Along a real
smooth change of the original links, a dot denotes its ordinary
derivative. The mass is fixed. Matrix trace norm, written `|| ||_1`,
means the sum of all singular values of the full displayed one-particle
matrix. It is not a restricted source-coefficient norm.

The number-conserving derivative is exactly

\[
G^{-1/2}\dot G G^{-1/2}
=\operatorname{Tr}(B_m^{-1}\dot B_m)I
-c^\dagger B_m^{-1/2}\dot B_m B_m^{-1/2}c.
\tag{2}
\]

Indeed `Gamma` preserves products, adjoints and positive square roots.
Differentiate `det B_m` and insert the two half factors into the
derivative of `Gamma(B_m^(-1))`. This gives (2) with its scalar trace
term; no commutativity of `B_m` and its derivative is used.

Every even polynomial made solely from annihilators commutes with every
other such polynomial. Thus

\[
\dot E=-\tfrac12c^T\dot A_{\rm can}c\,E.
\tag{3}
\]

The full polar source identity of the parent gives
`G^(-1/2)cG^(1/2)=B_m^(-1/2)c`. Combining all three product derivatives
of (1) therefore proves

\[
\begin{aligned}
&(F_m^{\rm can})^{-1/2}\dot F_m^{\rm can}
                         (F_m^{\rm can})^{-1/2}\\
={}&U\Bigl[\operatorname{Tr}(B_m^{-1}\dot B_m)I
-c^\dagger B_m^{-1/2}\dot B_m B_m^{-1/2}c\\
&\quad-\tfrac12c^TB_m^{-T/2}\dot A_{\rm can}B_m^{-1/2}c
-\tfrac12c^\dagger B_m^{-1/2}\dot A_{\rm can}^\dagger
                         B_m^{-T/2}(c^\dagger)^T\Bigr]U^\dagger.
\end{aligned}
\tag{4}
\]

The transpose and creator order in (4) are the canonical ones.
The two pairing terms are adjoints. In particular this calculation
does not freeze the polar factor while differentiating the density.

For a Hermitian one-particle matrix, the eigenvalues of its full
second quantization are all subset sums of its eigenvalues. The scalar
trace in (2) changes these to the complementary subset sums. Hence the
norm of (2) is at most
`||B_m^(-1/2) dot B_m B_m^(-1/2)||_1`.

For a complex antisymmetric one-particle matrix, its singular values
occur in equal pairs. A unitary change of the complete canonical modes
puts its annihilation pairing and its adjoint into commuting two-mode
terms. Each term has extremal eigenvalues equal to plus and minus one
member of the singular-value pair. Retaining every pair gives the exact
norm of their Hermitian sum as half the trace norm of that antisymmetric
matrix. This is a calculation on the entire Fock representation; no
physical modes or states are removed.

Since `B_m >= (1+m)I`, equation (4) consequently proves

\[
\boxed{
\left\|(F_m^{\rm can})^{-1/2}\dot F_m^{\rm can}
                            (F_m^{\rm can})^{-1/2}\right\|
\le\frac{\|\dot B_m\|_1+\tfrac12\|\dot A_{\rm can}\|_1}{1+m}.}
\tag{5}
\]

All determinants and pairing terms in the original density are included
in this estimate. For the uniform mass direction, replacing `dot B_m`
by the identity and `dot A_can` by zero recovers the already established
bound `6N^3/(1+m)`; the new application below uses the actual finite
support of a gauge-link derivative.

## 2. Original adjoint-link constants and finite changes

Use the original physical displacement convention of
[the complete kernel comparison](sources/physical_scale_kernel_comparison.md):

\[
U_\ell(s)=\exp\!\left(\frac{igs}{2}
                   A_\ell\mathbin\cdot\sigma\right)U_\ell,
\qquad 0\le s\le1,
\tag{6}
\]

on the chosen spatial links. All remaining links are unchanged.
`A_ell` denotes exactly the real three-component increment used in that
parent theorem. The derivative of its adjoint three-color transporter
has singular values `g|A_ell|, g|A_ell|, 0`. The canonical two-spinor
multiplicity is retained. In

\[
B_m=(m+4)I-\tfrac12\sum_{i=1}^3(T_i+T_i^\dagger),\qquad
A_{\rm can}=\tfrac i2\sum_{i=1}^3
                (\epsilon\sigma_i)(T_i-T_i^\dagger),
\tag{7}
\]

each link derivative has both endpoint blocks. Their singular values
are the singular values of the link derivative, each multiplied by
one half and repeated for both endpoints and both spinor positions.
Therefore, for one original spatial link with distinct endpoints,

\[
\|\dot B_m\|_1=4g|A_\ell|,
\quad\|\dot A_{\rm can}\|_1=4g|A_\ell|,
\quad\|\dot B_m\|=\|\dot A_{\rm can}\|=\tfrac g2|A_\ell|.
\tag{8}
\]

All admitted B08 periods have distinct nearest-neighbor endpoints.
For many changed links the triangle inequality gives the sums of
these prices, retaining repeated occurrences when present.
Equation (5) becomes

\[
-\frac{6g}{1+m}\sum_\ell|A_\ell|\,F_m^{\rm can}(s)
\le\frac{dF_m^{\rm can}(s)}{ds}
\le\frac{6g}{1+m}\sum_\ell|A_\ell|\,F_m^{\rm can}(s).
\tag{9}
\]

The sum is over the changed original spatial links, not the ambient
lattice. Scalar integrating factors in the two operator inequalities
give the finite comparison

\[
\boxed{
e^{-\frac{6g}{1+m}\sum_\ell|A_\ell|}F_m^{\rm can}(U)
\le F_m^{\rm can}(U')
\le e^{\frac{6g}{1+m}\sum_\ell|A_\ell|}F_m^{\rm can}(U).}
\tag{10}
\]

The matrices at different values of `s` need not commute. Their real
gauge fields remain arbitrary compact fields throughout. This bound
does not require a small-field condition or a positive pointwise
Majorana Pfaffian.

## 3. Complete source-map derivative, including changing rows

Keep the full conjugation matrix `S` from the
[parent polar-derivative proof](sources/polar_source_mass_derivatives.md),
equation (3). Differentiating its triangular congruence, and conjugating
the result by the inverse square root of its positive diagonal factor,
gives diagonal blocks

\[
B_m^{-1/2}\dot B_mB_m^{-1/2},\qquad
-B_m^{-T/2}\dot B_m^TB_m^{-T/2},
\]

and the two adjoint off-diagonal blocks

\[
B_m^{-T/2}\dot A_{\rm can}B_m^{-1/2},\qquad
B_m^{-1/2}\dot A_{\rm can}^\dagger B_m^{-T/2}.
\]

The diagonal pair has norm at most `||dot B_m||/(1+m)`;
the off-diagonal Hermitian pair has norm at most
`||dot A_can||/(1+m)`. The full relative derivative thus obeys

\[
-\frac{\|\dot B_m\|+\|\dot A_{\rm can}\|}{1+m}S
\le\dot S
\le\frac{\|\dot B_m\|+\|\dot A_{\rm can}\|}{1+m}S.
\tag{11}
\]

Apply the full resolvent integral used in the parent proof, with
`||S^(-1/2)|| <= 4 sqrt(max(7+m,(1+m)^(-1)))`. Equations (8) and (11)
give

\[
\left\|\frac{dS^{-1/2}}{ds}\right\|
\le\frac{2g\sqrt{\max\{7+m,(1+m)^{-1}\}}}{1+m}
                         \sum_\ell|A_\ell|.
\tag{12}
\]

The exact half-conjugation is still `S^(-1/2)`. Hence (12) includes
the change of the polar unitary. On `|m|<=1/2592`, comparison with the
original undifferentiated row majorant gives the factor less than
`6g sum_ell |A_ell|`, using the same exact integer inequality
`4*18145/2591 < 36` as in the parent.

The hat in the following display is the original complete
density-centered coherent source map, with every coincident monomial
ordered before mapping. For the original Majorana coefficient rows
`f_j(U(s))`, which may themselves change with the original gauge
fields, the complete degree-`r` polynomial satisfies

\[
\boxed{\begin{aligned}
&\left\|\frac d{ds}
\widehat{(f_1\lambda)\cdots(f_r\lambda)}\right\|\\
&\le\left(\frac{72}{\sqrt{2591}}\right)^r
\left[
6rg\sum_\ell|A_\ell|\prod_{j=1}^{r}\|f_j\|_2
+\sum_{k=1}^{r}\|\dot f_k\|_2
                      \prod_{j\ne k}\|f_j\|_2\right].
\end{aligned}}
\tag{13}
\]

The proof keeps all coherent halves, creator-order signs and all source
degrees. The first sum differentiates the exact source map. The second
is the complete ordinary derivative of the coefficient rows; it cannot
be dropped for physical clovers, covariant differences or moving
coupling-dependent normalizations. The original coefficients of the
linear currents and cubic defect multiply these prices unchanged.

## 4. Full Wilson scalar action on an explicit fine-field domain

For this section allow the original fine-link displacement (6) in
four dimensions. Keep the original full Wilson action and its original
weight `exp(-S_W/g^2)`:

\[
\frac{S_W(U)}{g^2}
=\beta\sum_p\left(1-\tfrac12\operatorname{Tr}U_p\right),
\qquad \beta=4/g^2.
\tag{14}
\]

For every affected original plaquette assume `||I-U_p||<=g` at the
first input. Each original oriented traversal remains in its word.
Telescoping that word gives

\[
\|U'_p-U_p\|\le\frac g2
                \sum_{\ell\text{ traversed by }p}|A_\ell|.
\tag{15}
\]

For an SU(2) plaquette its exact price is `||I-U_p||^2/2`. The triangle
inequality for the two norms and their squares therefore gives

\[
\begin{aligned}
&\beta\left|
1-\tfrac12\operatorname{Tr}U'_p
-1+\tfrac12\operatorname{Tr}U_p\right|\\
&\le2\sum_{\ell\text{ traversed by }p}|A_\ell|
+\tfrac12\left(\sum_{\ell\text{ traversed by }p}|A_\ell|\right)^2.
\end{aligned}
\tag{16}
\]

In four dimensions every positive fine link occurs in six original
plaquettes, and every plaquette has four traversals. Summing (16) and
using the complete incidence count gives

\[
\boxed{
\frac{|S_W(U')-S_W(U)|}{g^2}
\le12\sum_\ell|A_\ell|+12\sum_\ell|A_\ell|^2.}
\tag{17}
\]

This is a bound on the actual original scalar exponent, with constants
independent of `g` and of unchanged links. Its exponent may grow with
the number of changed links. The domain is explicit; no probability
or suppression estimate for its complement is asserted. Equations
(10), (13) and (17) can be used together only while retaining the
entire noncommuting density/propagation word and complete physical
source. They do not imply a scalar relative bound for that word or
for the signed physical Pfaffian.

## 5. Finite verification and remaining inference

The companion verifier checks the complete six-mode density derivative
by independent exact matrix constructions, including nonreal pairing,
noncommuting one-particle mass/gauge directions and the determinant
trace term. It checks the full relative quadratic mark, every occupation
degree in the canonical density, and all original link/plaquette incidence
constants in their declared finite fixtures. Those checks do
not replace the written arbitrary-volume operator proof.

The new result supplies local gauge variation of the complete fine
canonical density and source maps, together with the full Wilson
scalar price on a stated real domain. A joint physical thermal/conditional
comparison, its connected parameter responses at the signal scale,
and a critical mass in the admitted trajectory remain open.
