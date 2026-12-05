# Actual current clover uncertainty across the complete polar frame

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/majorana`.
Issue #150, task `cliff40-16`, original Wilson–Majorana B08.3.3,
existing PR #292. Instruction input:
`35deed1870084fb8284d09dd254b9b13c4f57685`.
Physical source and native correction:
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.
The exact canonical polar factor and relative derivative input below
are read at `b0488542273b062a47e39808cd66a291639b0c0a`.

The previous [thermal contact proof][thermal], Section 2, established
a weighted polar comparison for a density commuting with the positive
polar factor. It explicitly did not apply that comparison to a current
density. The square-function estimate below replaces that extra
commutation condition by the current's already proved logarithmic
transfer moment. The author derived the integral estimate; the root
independently checked its tail constant and the exact physical placement.
The complete six-shift clover calculation is imported from
`/root/analytic_bridge`'s [uncertainty proof](full_clover_uncertainty.md).

The resulting bound is at the actual potential cut of the entire
propagated current. The local curvature denominator contains the full
spatial volume; the complete magnetic CAR sum gives the explicit bound
(21), independent of that volume at fixed coupling. No separated
magnetic mark or signed Ward numerator is inferred.

## 1. A polar estimate for arbitrary complete columns

Keep the existing full operators of [the thermal contact proof][thermal],
Section 2: `X=K^(1/2) sqrt(v)L=US`, with `S=|X|`,
and the ordinary constant one-link Haar translation `V_h`.
The subscript `h` means conjugation by that full unitary.
The original relative multiplication operators are

\[
\begin{aligned}
R&=(\sqrt vL)^{-1}
       [V_h\sqrt vL V_h^\dagger-\sqrt vL],\\
R_h&=(V_h\sqrt vL V_h^\dagger)^{-1}
       [V_h\sqrt vL V_h^\dagger-\sqrt vL].
\end{aligned}
\tag{1}
\]

Centrality of every original link convolution gives
`X_h-X=XR=X_hR_h`. The actual polar factors therefore obey

\[
S_h(I-U_h^\dagger U)+(I-U_h^\dagger U)S
=S_hR_h-R^\dagger S.
\tag{2}
\]

The full convolution is positive and injective, and the finite-volume
canonical multiplication factor is bounded and invertible. Both polar
unitaries act on the complete kinematic Hilbert space. The operator
norms of `S_h` and `S` are equal. Dividing (2) by this
common norm and integrating its exact Sylvester equation gives

\[
\begin{aligned}
I-U_h^\dagger U
={}&
\int_0^\infty
\frac{S_h}{\|S\|}
 e^{-uS_h/\|S\|}
 (R_h+R^\dagger)
 e^{-uS/\|S\|}\,du
-R^\dagger .
\end{aligned}
\tag{3}
\]

To verify the sign and ordering, integrate first only to a finite
upper endpoint. The derivative of
`exp(-u S_h/||S||) R^dagger exp(-u S/||S||)`
replaces the term with `R^dagger S` by minus `R^dagger`
and the displayed term with `S_h R^dagger`. The remaining
endpoint tends strongly to zero because both positive factors are
injective. The argument below also proves convergence on every
column in the stated logarithmic form domain.

Let `psi` be any normalized complete column with finite
`<-log(S/||S||)>`. Angular brackets here denote its positive
quadratic form. On `0<=u<=1`, the integral in (3) has norm
at most `||R_h+R^dagger||`.

For the part with `u>=1`, use operator Cauchy–Schwarz with
measure `du/u`. The complete left square function satisfies

\[
\int_1^\infty
u\,\frac{S_h^2}{\|S\|^2}e^{-2uS_h/\|S\|}\,du
\preceq
\int_0^\infty
u\,\frac{S_h^2}{\|S\|^2}e^{-2uS_h/\|S\|}\,du
=\frac14I.
\tag{4}
\]

For every scalar spectral value between zero and one, split the
right integral at its reciprocal. The part before that reciprocal
is bounded by minus its logarithm. In the remaining part, the
reciprocal of `u` is bounded by that spectral value. Hence the
full functional calculus gives

\[
\int_1^\infty e^{-2uS/\|S\|}\,\frac{du}{u}
\preceq
-\log(S/\|S\|)+\frac{e^{-2}}2I
\preceq-\log(S/\|S\|)+\frac12I.
\tag{5}
\]

No eigenvalue interval is deleted in (4)–(5). Combining them proves

\[
\begin{aligned}
&\left\|
\int_1^\infty
\frac{S_h}{\|S\|}e^{-uS_h/\|S\|}
(R_h+R^\dagger)e^{-uS/\|S\|}\psi\,du
\right\|\\
&\quad\le
\frac12\|R_h+R^\dagger\|
\left[\left\langle-\log(S/\|S\|)\right\rangle+\frac12\right]^{1/2}.
\end{aligned}
\tag{6}
\]

Equations (3) and (6) give the full arbitrary-column polar bound

\[
\boxed{
\|(U_h-U)\psi\|
\le
\max\{\|R\|,\|R_h\|\}
\left\{
3+
\left[\left\langle-\log(S/\|S\|)\right\rangle+\frac12\right]^{1/2}
\right\}.
}
\tag{7}
\]

The equality of the norms with `I-U_h^dagger U` and with
`U_h-U` follows by left multiplication by the full unitary
`U_h`. Equation (7) requires no commutation of a column
density with `S`. The same proof applies to a direct sum of
columns and to Hilbert–Schmidt columns by tensoring with the entire
spectator space.

## 2. Original current, both arcs, and the required moments

At this application,

\[
m=-\frac12,\qquad \beta\ge1,\qquad
3\mid N,\quad N\ge36,\quad t=N/3.
\tag{8}
\]

Use the original complete source
`Phi=v_1 chi^E+v_2 chi^B`, with coefficients independent of
the integrated fields and not both zero. Normalize the direct sum
of all four propagated columns

\[
T^{(t-2)/2}T_{\Phi_a}T^{(N-t-2)/2}
\tag{9}
\]

by the square root of its exact original summed squared norm
`N^3 Z_N <Phi,Phi>_t`. Both arcs and all four output spinors
are retained. The positive canonical presentation is
`T=sqrt(v)L^dagger K sqrt(v)L=S^2`.
Its complete polar partner is the original kinetic transfer.

The [native-reader correction][corrected], Section 5, supplies the
repaired sum of the two actual transfer logarithmic moments:
`(16/5)N^3(2640+80 log beta)`. Its complete positive left
term therefore gives

\[
\left\langle-\log(S/\|S\|)\right\rangle
=\frac12\left\langle-\log(T/\|T\|_{\mathrm{kin}})\right\rangle
\le\frac85 N^3(2640+80\log\beta).
\tag{10}
\]

This is the kinematic norm on both sides of the same full polar
equivalence; no physical and kinematic top eigenvalues are equated.

Transform the entire transfer, both arcs, and every entire source
together by `U`. In that kinetic presentation, the corrected
[source-plane theorem][plane], equation (28), proves

\[
\left\langle-\log(K_e/\lambda_0)\right\rangle_{\mathrm{kinetic}}
\le
\log\frac{54\pi\sqrt e}{25}+12\pi
+\frac32\log(1+4\beta)
+\frac{16}{15}(2640+80\log\beta).
\tag{11}
\]

The complete one-bond density derivative in [the canonical connection
proof][density], Section 3, gives
`||L^(-1) partial_e L||<=12`. The four incident spatial
plaquettes give `|partial_e log v|/2<=beta`.
Integration along the entire Haar flow therefore proves, in both
relative orders,

\[
\|R\|,\ \|R_h\|
\le e^{(\beta+12)|h|}-1.
\tag{12}
\]

The Haar translation commutes with the whole gauge convolution,
including all spectator links. The exact identity
`V_h U-U V_h=V_h(U-U_(-h))`, (7), and the complete-spectrum
Haar estimate in the uncertainty proof now give, for every one of
the three ordinary constant Haar directions and both signs,

\[
\begin{aligned}
\|(V_h-I)\psi_{\mathrm{potential}}\|
&\le
\left[3|h|\left\langle-\log(K_e/\lambda_0)\right\rangle_{\mathrm{kinetic}}
\right]^{1/2}\\
&\quad+
[e^{(\beta+12)|h|}-1]
\left\{
3+\left[\frac85N^3(2640+80\log\beta)+\frac12\right]^{1/2}
\right\},
\qquad 0<|h|\le1/\beta.
\end{aligned}
\tag{13}
\]

The subscripts on the columns specify only the two full unitary
presentations of (9). The right polar unitary on the Hilbert–Schmidt
spectator index does not change any displayed norm. Although an
individual Haar-translated column need not be gauge invariant,
all such column norms are taken in the complete kinematic space.
The original unshifted columns and their normalization remain physical.

## 3. Six full-clover differences at the actual potential cut

Choose the positive translation length explicitly:

\[
\begin{aligned}
h^{-1}={}&\beta
+288\left[
\log\frac{54\pi\sqrt e}{25}+12\pi
+\frac32\log(1+4\beta)
+\frac{16}{15}(2640+80\log\beta)\right]\\
&+20(\beta+12)
\left\{
3+\left[\frac85N^3(2640+80\log\beta)+\frac12\right]^{1/2}
\right\}.
\end{aligned}
\tag{14}
\]

This is positive and `h<=1/beta<=1`. For the direct sum of
the six translations, (11) and the first term of (13) give a norm
at most `sqrt(18/288)=1/4`. The second term has norm at most
one quarter as well: use `sqrt(6)<=5/2`,
`exp((beta+12)h)-1<=2(beta+12)h`, and the last term of
(14). The latter also ensures `(beta+12)h<=1/2`, the
domain of this exponential inequality. Hence

\[
\sum_{b=1}^{3}\sum_{\sigma=\pm1}
\|(V_{\sigma h}^{\,b}-I)\psi_{\mathrm{potential}}\|^2
\le\frac14.
\tag{15}
\]

For the original link `e=(x+j,i)`, use all three fixed
Haar directions and both signs. Under the ordinary left link change
`U_e -> exp(h T_b) U_e`, its positive leaf changes exactly as
`U_p -> U_p exp[-h U_j(x) T_b U_j(x)^(-1)]`.
These conjugated generators are a complete orthonormal set of adjoint
directions. The summed finite-difference identities
(8)–(9) in the uncertainty proof are invariant under that rotation.
Thus its exact six-shift calculation applies to the original full
clover at this potential cut. The other three leaves remain in that
clover and cancel only in its finite difference.

The general inequality in that proof, equation (14), before the
kinetic moment is substituted, is

\[
\sum_k\left\langle(F_{ij}^k(x))^2\right\rangle_{\mathrm{potential}}
\ge
\frac{h^2}{
800\sum_{b,\sigma}
\|(V_{\sigma h}^{\,b}-I)\psi_{\mathrm{potential}}\|^2+288h^2}.
\tag{16}
\]

Combining (15)–(16) proves the actual-current potential-cut floor

\[
\boxed{
\sum_k\left\langle(F_{ij}^k(x))^2\right\rangle_{\mathrm{potential}}
\ge\frac1{200h^{-2}+288},
}
\tag{17}
\]

where every constant in `h` is given by (14). This applies
to all original fields and every nonzero original source-plane
combination (9). It assumes no plaquette expectation or flat-field
restriction.

## 4. Complete magnetic CAR contact in that same current form

The canonical row in [the original color–fermion contraction][car]
obeys, with all four output spinors and the full spatial coefficient
vector,

\[
\sum_a(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a
=2\sum_{i<j}F_{ij}^{T}B_{-1/2}^{-1}F_{ij}\,I
\succeq
\frac4{13}\sum_{x,i<j,k}(F_{ij}^k(x))^2I.
\tag{18}
\]

The inverse matrix keeps all offsite and off-diagonal color entries.
Inserting (17) for all `3N^3` spatial clovers in this same
normalized full current form gives

\[
\boxed{
\left\langle
\sum_a(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a
\right\rangle_{\mathrm{potential}}
\ge
\frac{12N^3}{13(200h^{-2}+288)}.
}
\tag{19}
\]

This is the full Hilbert-space product of the canonical magnetic
row with the propagated columns (9). It is not asserted to be
the coherent image of a coincident bare Grassmann product.

The complete spatial sum permits an explicit bound independent of the
spatial volume at fixed `beta`. The root supplied the following
corollary, and the author checked its constants. Since `N>=36`,
`N^(3/2)>=216`, `2N^3>=93312`, and
`288/N^3<=1/162`. Dividing (14) by `N^(3/2)` gives

\[
\begin{aligned}
\frac{h^{-1}}{N^{3/2}}
\le{}&
\frac1{216}\left\{
\beta+60(\beta+12)
+288\left[
\log\frac{54\pi\sqrt e}{25}+12\pi
+\frac32\log(1+4\beta)
+\frac{16}{15}(2640+80\log\beta)\right]\right\}\\
&+20(\beta+12)
\left[\frac85(2640+80\log\beta)+\frac1{93312}\right]^{1/2}.
\end{aligned}
\tag{20}
\]

Consequently (19) implies the fully explicit same-current contact bound

\[
\boxed{
\begin{aligned}
&\left\langle
\sum_a(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a
\right\rangle_{\mathrm{potential}}\\
&\quad\ge
\frac{12}{
13\left[
200\left\{
\frac{\displaystyle
\beta+60(\beta+12)
+288\left[
\log\frac{54\pi\sqrt e}{25}+12\pi
+\frac32\log(1+4\beta)
+\frac{16}{15}(2640+80\log\beta)\right]}{216}
+20(\beta+12)
\left[\frac85(2640+80\log\beta)+\frac1{93312}\right]^{1/2}
\right\}^{2}
+\frac1{162}
\right]}.
\end{aligned}
}
\tag{21}
\]

Equations (17)–(21) remove the previous current-density commutation
obstacle at this precise cut. The extensive moment (10) has been kept
throughout; its explicit spatial-volume factor is compensated by the
complete spatial CAR sum only in (19)–(21). These results do not commute
the magnetic row through an arc, compare it to a different marked source,
establish the original reader slope, or infer the negative Ward
numerator. B08.3.3 and the original score remain unchanged.

## 5. Exact verification and imported sources

`check_full_current_polar_uncertainty.py` checks the
Sylvester sign and full relative orders on complete noncommuting
matrix fixtures, the integral multiplier, the scalar square-function
constant, all six-shift rational budgets, and the complete CAR
normalization factors. The all-spectrum integral and domain argument
is the proof (2)–(7), not an inference from a finite fixture.

The complete-clover calculation is imported at SHA-256
`0292ee0051a26ce1678337a5514ade858a8c4177d4709bc5f4f1fb8ede25bbf5`.
The source-plane and native correction below are both read at the
same immutable physical-source commit. The additional canonical
relative derivative and polar identities are read at the explicit
later immutable commit. No historical mixed-frame test is used.

[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b0488542273b062a47e39808cd66a291639b0c0a/n1/research/november_b08_ward_sign_20261202/analytic_continuation_20261205/thermal_clover_contact_lower_bound.md
[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b0488542273b062a47e39808cd66a291639b0c0a/n1/research/november_b08_ward_sign_20261202/analytic_continuation_20261205/complete_car_density_connection.md
[corrected]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/native_reader_frame_correction.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[car]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/original_color_fermion_contraction.md
