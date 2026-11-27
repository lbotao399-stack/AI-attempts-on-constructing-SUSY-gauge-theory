# Complete polar source maps: two mass derivatives without a volume cost

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_mass`.  
Issue149 / original Wilson–Majorana B08; scientific parent
`74550a0e38db543b07de0ee34fc4efd85aec0222`.

**Proved supplier.** The first and second ordinary mass derivatives of
the complete density-centered coherent source map have bounds depending
on source degree and row norms, with no spatial-volume factor. They
include the derivative of the polar factor. The same bounds hold for
every real spatial mass direction of supremum norm at most one, including
the uniform bare-mass direction. All gauge fields are arbitrary compact
fields and every occupation/source degree is retained.

These estimates concern the explicit source maps inside the actual
transfer words. The differentiated density/propagation factors remain
in those words. No bound on their connected physical mass covariance,
relative current determinant, or tuned trajectory is inferred. B08 stays
open and the accepted Wilson score stays 40.

## 1. Original density and the entire conjugation matrix

Use the canonical density and source ordering of
[the signed-mass transfer](sources/signed_mass_transfer_boundary.md),
[the local mass-source proof](sources/local_mass_sources.md), and
[the complete polar source theorem](sources/pairing_independent_source_bound.md).
There are six canonical complex modes per spatial site, representing all
twelve original Majorana coordinates. With the original spatial adjoint
shifts and their full spin indices,

\[
\begin{aligned}
B_m&=(m+4)I-\frac12\sum_{i=1}^{3}(T_i+T_i^\dagger),\\
A_{\rm can}&=\frac{i}{2}\sum_{i=1}^{3}
  (\epsilon\sigma_i)(T_i-T_i^\dagger),\\
F_m^{\rm can}&=
 e^{-c^TA_{\rm can}c/2}\det B_m\,\Gamma(B_m^{-1})
 e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
\end{aligned}                                                     \tag{1}
\]

Every adjoint shift is unitary and every displayed spin matrix has norm
one. Thus the full one-particle operators, at arbitrary compact links,
satisfy

\[
(1+m)I\le B_m\le(7+m)I,\qquad
\|A_{\rm can}\|\le3.                                             \tag{2}
\]

The matrix `S` is exactly the full annihilator/creator conjugation matrix
from equation (5) of the pinned local mass-source proof:

\[
S=
\begin{pmatrix}I&A_{\rm can}^{\dagger}\\0&I\end{pmatrix}
\begin{pmatrix}B_m&0\\0&B_m^{-T}\end{pmatrix}
\begin{pmatrix}I&0\\A_{\rm can}&I\end{pmatrix},
\qquad
F_m^{\rm can}
\begin{pmatrix}c\\c^\dagger\end{pmatrix}
(F_m^{\rm can})^{-1}
=S\begin{pmatrix}c\\c^\dagger\end{pmatrix}.                       \tag{3}
\]

The transpose in the second block is required by the creator convention.
Both diagonal blocks are positive Hermitian matrices. The first and last
factors in (3) are adjoints, so `S` is positive Hermitian. Their norms and
inverse norms are at most four. Consequently, for every real `m>-1`,

\[
\|S^{-1/2}\|
\le4\sqrt{\max\{7+m,(1+m)^{-1}\}}.                              \tag{4}
\]

This is a one-particle estimate. It uses neither a minimum eigenvalue of
the full Fock density nor a norm of its extensive pairing exponential.

Positive functional calculus in the complete finite Fock space gives the
exact half-conjugation identity

\[
(F_m^{\rm can})^{-1/2}
\begin{pmatrix}c\\c^\dagger\end{pmatrix}
(F_m^{\rm can})^{1/2}
=S^{-1/2}\begin{pmatrix}c\\c^\dagger\end{pmatrix}.                \tag{5}
\]

Indeed conjugation by the positive `F_m^can` acts diagonally with positive
eigenvalue ratios on the complete matrix algebra. Its invariant linear
annihilator/creator space has matrix `S`. Applying the positive inverse
square root to that operator gives (5). This is an invariant algebraic
space, not a restriction of physical states or a removal of fields.

In particular, (5) differentiates both parts of the older polar identity

\[
(F_m^{\rm can})^{-1/2}c_i(F_m^{\rm can})^{1/2}
=U\left(\sum_j(B_m^{-1/2})_{ij}c_j\right)U^\dagger,
\quad
U=(F_m^{\rm can})^{-1/2}
 e^{-c^TA_{\rm can}c/2}
 [\det B_m\Gamma(B_m^{-1})]^{1/2}.                               \tag{6}
\]

No derivative of `U` is set to zero.

## 2. Exact first and second matrix derivatives

For the uniform mass derivative, `B_m'=I` and `B_m''=0`. Direct
differentiation of the middle factor of (3) gives

\[
\begin{aligned}
\partial_m S
&=\begin{pmatrix}I&A_{\rm can}^{\dagger}\\0&I\end{pmatrix}
 \begin{pmatrix}I&0\\0&-B_m^{-T}B_m^{-T}\end{pmatrix}
 \begin{pmatrix}I&0\\A_{\rm can}&I\end{pmatrix},\\
\partial_m^2 S
&=\begin{pmatrix}I&A_{\rm can}^{\dagger}\\0&I\end{pmatrix}
 \begin{pmatrix}0&0\\0&2B_m^{-T}B_m^{-T}B_m^{-T}\end{pmatrix}
 \begin{pmatrix}I&0\\A_{\rm can}&I\end{pmatrix}.
\end{aligned}                                                    \tag{7}
\]

Thus, as full matrix inequalities,

\[
-\frac{S}{1+m}\le\partial_mS\le\frac{S}{1+m},\qquad
0\le\partial_m^2S\le\frac{2S}{(1+m)^2}.                        \tag{8}
\]

The positive inverse-square-root integral and its two full derivatives are

\[
S^{-1/2}=\frac1\pi\int_0^\infty
 u^{-1/2}(S+uI)^{-1}\,du,                                       \tag{9}
\]

\[
\partial_mS^{-1/2}
=-\frac1\pi\int_0^\infty u^{-1/2}
 (S+uI)^{-1}(\partial_mS)(S+uI)^{-1}\,du,                        \tag{10}
\]

\[
\begin{aligned}
\partial_m^2S^{-1/2}
=\frac1\pi\int_0^\infty u^{-1/2}\bigl[&
2(S+uI)^{-1}(\partial_mS)(S+uI)^{-1}
 (\partial_mS)(S+uI)^{-1}\\
&-(S+uI)^{-1}(\partial_m^2S)(S+uI)^{-1}\bigr]du.
\end{aligned}                                                    \tag{11}
\]

All products are ordered as written. The first matrix derivative need
not commute with `S`.

Spectral integration of the positive matrix `S` gives

\[
\frac1\pi\int_0^\infty u^{-1/2}
(S+uI)^{-1}S(S+uI)^{-1}\,du=\frac12S^{-1/2}.                    \tag{12}
\]

Inserting the first order inequality (8) into (10) therefore proves

\[
-\frac{S^{-1/2}}{2(1+m)}
\le\partial_mS^{-1/2}
\le\frac{S^{-1/2}}{2(1+m)}.                                    \tag{13}
\]

For clarity, the noncommuting estimate required for the quadratic term
in (11) is

\[
\begin{aligned}
0\le &(S+uI)^{-1}(\partial_mS)(S+uI)^{-1}
             (\partial_mS)(S+uI)^{-1}\\
\le &\frac1{(1+m)^2}(S+uI)^{-1}S(S+uI)^{-1}.
\end{aligned}                                                    \tag{14}
\]

To verify it, conjugate the first derivative by `S^(-1/2)`; its norm
is at most `1/(1+m)` by (8). The intervening positive contraction
`S(S+uI)^(-1)` has norm at most one. For any Hermitian matrix of norm
at most `1/(1+m)`, its congruence with that contraction is bounded by
`1/(1+m)^2` times the identity. Conjugating back gives (14). This
argument never squares a noncommuting Loewner inequality.

Both terms in the integrand of (11), before their subtraction, are
positive. Equations (8), (12), and (14) bound each integrated term by
`S^(-1/2)/(1+m)^2`. Their difference therefore obeys

\[
-\frac{S^{-1/2}}{(1+m)^2}
\le\partial_m^2S^{-1/2}
\le\frac{S^{-1/2}}{(1+m)^2}.                                   \tag{15}
\]

Combining (4), (13), and (15) gives

\[
\boxed{\begin{aligned}
\|\partial_mS^{-1/2}\|
&\le\frac{2\sqrt{\max\{7+m,(1+m)^{-1}\}}}{1+m},\\
\|\partial_m^2S^{-1/2}\|
&\le\frac{4\sqrt{\max\{7+m,(1+m)^{-1}\}}}{(1+m)^2}.
\end{aligned}}                                                   \tag{16}
\]

### Every bounded spatial mass direction

The same calculation works with the original mass profile `m(x)` and
the variation `m(x)+s delta m(x)`, where every `m(x)>-1` and
`max_x |delta m(x)|<=1`. Replace `1+m` in (8), (13)--(16) by
`1+min_x m(x)`, and replace `7+m` in (4), (16) by
`7+max_x m(x)`. In (7), each identity in a first derivative becomes
`diag_x(delta m(x))` and the lower second derivative becomes

\[
2B_m^{-T}\operatorname{diag}_x(\delta m(x))^T
 B_m^{-T}\operatorname{diag}_x(\delta m(x))^TB_m^{-T}.             \tag{17}
\]

Its middle Hermitian matrix occurs twice, so (17) is positive, also
for signed directions. Its relative bound is the second inequality
in (8). This proves the full-direction assertion without summing an
individual bound over spatial sites. It is a bound on the derivative
in the stated direction, not a bound on the sum of the norms of all
separate local derivatives.

## 3. Every complete coherent polynomial and both mass contacts

The complete density-centered source map is the map denoted by a hat in
the pinned polar source theorem. Its ordered coherent monomial is

\[
\begin{aligned}
&\widehat{\psi_{i_1}\cdots\psi_{i_r}
                       \bar\psi_{j_1}\cdots\bar\psi_{j_s}}\\
&=(F_m^{\rm can})^{-1/2}
 c_{i_1}\cdots c_{i_r}F_m^{\rm can}
 c_{j_1}^{\dagger}\cdots c_{j_s}^{\dagger}
 (F_m^{\rm can})^{-1/2}.
\end{aligned}                                                    \tag{18}
\]

The creator order in (18) is the original one. This is the map of the
entire coincident polynomial, including its original Grassmann sign.
Its factors are the annihilation rows from (5) followed by their
adjoint creator rows. A general linear fermionic operator with coefficient
row `f` has norm at most `||f||_2`: its canonical anticommutator with its
adjoint is `||f||_2^2 I`. Thus (16) bounds each first and second
derivative row in (18).

The undifferentiated annihilation rows have the sharper bound already
proved by (6), namely `(1+m)^(-1/2)` per row. On the whole original
signed cap `|m|<=1/2592`, the derivative-to-value majorant ratios from
(16) satisfy the exact elementary inequalities

\[
\begin{aligned}
2\sqrt{\frac{18145}{2591}}&<6,\\
\frac{4\cdot2592\sqrt{18145}}{2591\sqrt{2591}}&<11,\\
\frac{4\cdot18145}{2591}&<29.
\end{aligned}                                                    \tag{19}
\]

The third inequality bounds the product of two first-row derivative
ratios directly; it is stronger than squaring the first displayed
rounded bound. All three inequalities are verified by squaring positive
quantities and comparing integers.

For any mass-independent complete Majorana coefficient rows
`f_1,...,f_r`, the exact full polynomial satisfies

\[
\boxed{\begin{aligned}
\left\|\widehat{(f_1\lambda)\cdots(f_r\lambda)}\right\|
&\le\left(\frac{72}{\sqrt{2591}}\right)^r
                  \prod_{j=1}^r\|f_j\|_2,\\
\left\|\partial_m\widehat{(f_1\lambda)\cdots(f_r\lambda)}\right\|
&\le6r\left(\frac{72}{\sqrt{2591}}\right)^r
                  \prod_{j=1}^r\|f_j\|_2,\\
\left\|\partial_m^2\widehat{(f_1\lambda)\cdots(f_r\lambda)}\right\|
&\le[11r+29r(r-1)]
 \left(\frac{72}{\sqrt{2591}}\right)^r
                  \prod_{j=1}^r\|f_j\|_2.
\end{aligned}}                                                   \tag{20}
\]

For `r=0`, the map is the identity and both derivatives vanish exactly.
For `r>=1`, expand each full row into its two coherent halves and keep
all `2^r` choices. Put each entire monomial into the order (18), retaining
its sign. The first product derivative has exactly `r` marked factors;
the second has `r` second-marked factors and `r(r-1)` ordered pairs of
first-marked factors. Apply (19) before summing the coherent choices.
The sum of the two half-row norms is at most `sqrt(2)||f_j||_2`.
This proves (20) with every source degree, including saturation.

The same bounds hold for any of the bounded profile directions above
on the full signed profile cap. Arbitrary linear combinations of source
monomials obey the corresponding complete coefficient majorant. No
coefficient of the original source polynomial is removed.

For example the existing coincident contact and its full two derivatives
are, for the uniform mass direction,

\[
\begin{aligned}
\widehat{\bar\psi_i\psi_j}
 -\widehat{\bar\psi_i}\widehat{\psi_j}
 &=-(B_m^{-1})_{ji}I,\\
\partial_m\bigl[
\widehat{\bar\psi_i\psi_j}
 -\widehat{\bar\psi_i}\widehat{\psi_j}\bigr]
 &=(B_m^{-2})_{ji}I,\\
\partial_m^2\bigl[
\widehat{\bar\psi_i\psi_j}
 -\widehat{\bar\psi_i}\widehat{\psi_j}\bigr]
 &=-2(B_m^{-3})_{ji}I.
\end{aligned}                                                    \tag{21}
\]

For a profile direction, replace the last two matrices by
`B_m^(-1) diag(delta m) B_m^(-1)` and
`-2 B_m^(-1) diag(delta m) B_m^(-1) diag(delta m) B_m^(-1)`.
The scalar terms in (21) are retained.

## 4. Exact use in the physical current strips

All hopping-to-canonical factors cancel in the complete coherent
polynomial before differentiation, as proved in the parent
[physical first-response calculation](sources/physical_connected_first_response.md),
equations (1)--(4). Therefore (20) includes the actual source normalization;
there is no omitted mass derivative of a hopping prefactor.

In the original four-step strip, insert the original polynomial before
all interior coherent integrations, exactly as in
[the full strip Ward theorem](sources/full_ward_defect_adjoint.md).
At every occupied slice use the exact identity

\[
c_{i_1}\cdots c_{i_r}F_m^{\rm can}
c_{j_1}^{\dagger}\cdots c_{j_s}^{\dagger}
=(F_m^{\rm can})^{1/2}
 \widehat{\psi_{i_1}\cdots\psi_{i_r}
          \bar\psi_{j_1}\cdots\bar\psi_{j_s}}
 (F_m^{\rm can})^{1/2}.                                       \tag{22}
\]

The gauge coefficients may depend on every link of the original strip.
Equation (20) holds pointwise in that full compact link history. Each
coherent placement keeps its own density factors in (22), with all
kinetic factors, endpoint half densities, interior densities, Haar
integrations and odd permutations in their original order.

Differentiating the full strip is the ordinary ordered product rule:
one class of terms differentiates the source maps in (22), and the
other differentiates one or two of the density factors. Equation (20)
supplies a volume-independent bound for the first class. A source at
several slices has the same degree counts `r` and `r(r-1)` after
summing over all of its placements. The full physical source degree,
rather than the size of the ambient lattice, enters these counts.

For the original current sources, `chi`, `S_mu` and `T_0` are linear
in the original gluino, so their source-map prices are 6 and 11 times
the complete original coefficient-row majorant. For the original
point-split cubic term of `B_0`, the prices are 18 and 207, since

\[
6\cdot3=18,\qquad 11\cdot3+29\cdot3\cdot2=207.                 \tag{23}
\]

The linear part of `B_0` retains its own price 6 and 11. Curvature,
clover-plane sums, covariant differences, endpoint Lie derivatives,
spinor/color tensors, and the original `g^2/4` coefficient are not
replaced by the constants in (23): their original coefficient-row
majorants must multiply the displayed prices. The centered differences
in the four-step kernels remain exactly

\[
T_{\partial_0^cS_0}^{(4)}
=\frac12\bigl(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2\bigr),
\quad
T_{\partial_0^cT_0}^{(4)}
=\frac12\bigl(T^2T_{T_0}^{(2)}-T_{T_0}^{(2)}T^2\bigr).          \tag{24}
\]

Both terms and every derivative of their complete transfer products are
kept. There is no assertion that a joint spacetime gauge coefficient
is a commuting bounded multiplier at a single time slice.

## 5. Remaining connected estimate

The estimates remove the minimum-Fock-eigenvalue price from the
**explicit source-map marks** in the complete physical first-mark Gram.
They do not remove the derivatives of the thermal propagation or of
the interior and boundary density factors. Those remaining terms
contain the original connected mass insertion after physical
normalization. Local positive order of a transfer does not by itself
give a small relative derivative of a source-decorated thermal word.

In particular, summing a mass direction inside (20) is not an estimate
of the global physical susceptibility. The complete first-mark Gram,
the interacting determinant margin and critical-mass matching still
require their original quantitative input after both independent
coarse integrations. The common physical partition and all explicit
bare-mass scalar cancellations remain those of the parent theorem.
Fixed-bare RC and fixed-output RC-prime are not identified; (20) is a
mass estimate and supplies no coupling derivative.

## 6. Verification and provenance

`verify_polar_source_mass_derivatives.py --check` checks the exact
complete six-mode Fock algebra with nonzero nonreal pairing and
noncommuting mass-direction matrices. It checks both derivatives of
the full conjugation matrix and complete source maps, all coincident
contacts, and a negative control that omits the polar-factor derivative.
Its certificate distinguishes rational matrix identities from complete
coefficient identities checked over finite fields. These finite fixtures
do not stand in for a physical Wilson path integral. Equations (1)--(24)
are the analytic arbitrary-volume argument.

The exact negative control already fails in the uniform mass direction
of the complete two-mode (four-state) subfixture: freezing `U` in (6)
changes the first annihilation-source derivative by an operator whose
squared Hilbert--Schmidt norm on those four states is `26/625`. The two
noncommuting profile subfixtures give the positive exact four-state
values `12493/78125000` and `205946/2197265625`. Embedding any one of
these operators with the identity on the remaining four modes multiplies
its squared Hilbert--Schmidt norm by sixteen. The quoted values are
the complete four-state subfixture norms, whereas the six-mode source
intertwiner and finite-field coefficient checks described above retain
all 64 states. Thus testing only the derivative of `B_m^(-1/2)` would
miss a finite contribution even before the physical thermal covariance
is considered.

The immutable source registry records every imported file's exact commit,
path, Git blob, byte count, and SHA256. A separately attributed internal
AI review is required. No external human review or proof-assistant
verification is claimed.
