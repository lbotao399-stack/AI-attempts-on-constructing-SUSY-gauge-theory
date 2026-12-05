# Actual thermal clover and magnetic contact lower bounds

5 December 2026. Human operator: Li Botao. Author: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/overlap_audit`. Existing Issue150, task
`cliff40-16`, PR292. Scientific input
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07`; instruction main
`e845c9e2142ea5f679c229685ccc703efa0a819e`.

The original physical thermal trace, every gauge representation, all
`6N^3` canonical modes and all four magnetic output spinors are retained.
At `m=-1/2`, `beta>=128`, `3|N`, `N>=36`, the actual conclusions are

\[
\boxed{\begin{aligned}
\sum_k\left\langle (F_{ij}^k(x))^2\right\rangle_{
 \mathrm{thermal,potential}}
&\ge\frac1{16384\beta^2},\\
\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\mathrm{phys}}
 \left[T^N(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a\right]
&\ge\frac3{53248\beta^2}.
\end{aligned}}                                                     \tag{1}
\]

The clover in the first line is the complete original four-leaf clover.
The second line is the contact endpoint of the original padded magnetic
marked source. It is not an identification with a separately multiplied
coherent image of coincident Grassmann fields.

The root proposed applying finite-shift uncertainty to the full clover
and requested this thermal bridge. The author supplied the weighted
polar estimate and actual thermal trace bounds. `/root/source_integrability`
checked the polar placement and suggested the fixed shift that improves
the final power from three to two. These are disclosed contributions;
the distinct final review is separate.

## 1. Both actual thermal moments

Use the original full canonical factor and its complete coherent source
frame from [the magnetic contraction][car], equations(2), (3), (6), (12):

\[
\begin{gathered}
F_m^{\mathrm{can}}=LL^\dagger,\qquad
L=e^{-c^TA_{\mathrm{can}}c/2}(\det B_m)^{1/2}
                      \Gamma(B_m^{-1/2}),\\
\tfrac12I\le B_m\le\tfrac{13}{2}I,
\qquad
F_m^{\mathrm{can}}\le
 e^{18N^3}(13/2)^{6N^3}I\le e^{40N^3}I.               \tag{2}
\end{gathered}
\]

Here `Gamma` includes every exterior degree. The canonically presented
potential transfer is `T=sqrt(v)L^dagger K sqrt(v)L`. Its full polar
partner is `K^(1/2)vF_m^can K^(1/2)`. The already established pointwise
unitary from the positive-root potential frame commutes with scalar gauge
multipliers. The entire transfer and every complete source are transformed
together; their physical trace and `Z_N` are unchanged.

The complete kinematic trace of `K` is `2^(6N^3)`: each original gauge
convolution has trace one and every Fock state remains. Thus
`Tr_phys T<=exp(46N^3)`. The constant gauge function tensored with the
fully occupied canonical state is a normalized **physical** vector.
Its full density matrix element is one. Equations(15)--(16) of
[the actual-moment proof][moments] therefore give a lower bound on the
physical top eigenvalue itself:

\[
\begin{aligned}
\|T\|_{\mathrm{phys}}
&\ge\lambda_0^{3N^3}e^{-3N^3/2}
                    (1536\beta^{3/2})^{-3N^3},\\
\lambda_0
&\ge\frac{e^{-1/2}}{24\beta^{3/2}},\\
\log\frac{\operatorname{Tr}_{\mathrm{phys}}T}
               {\|T\|_{\mathrm{phys}}}
&\le N^3[49+3\log36864+9\log\beta].                     \tag{3}
\end{aligned}
\]

For the second line, integrate the one-link convolution over its Haar
ball of angle at most `1/sqrt(beta)`. Its action is at most `1/2` and
its measure is at least `1/(24 beta^(3/2))`. The first line uses all
`3N^3` smaller link balls of radius `1/(4 sqrt(beta))`, exactly as in
the cited proof. No physical and kinematic top eigenvalues are equated.

Normalize every physical transfer eigenvalue by `||T||_phys`. With
the original thermal weights proportional to its `N`th power, Jensen
applied to the exponential with exponent `N-1` gives

\[
\left\langle-\log\frac T{\|T\|_{\mathrm{phys}}}\right\rangle
\le\frac1{N-1}\log\frac{\operatorname{Tr}_{\mathrm{phys}}T}
                              {\|T\|_{\mathrm{phys}}}.
\]

Indeed the normalized thermal partition is at least one, and the
exponential moment on the right is the complete first-power trace
divided by that partition. No spectral term is removed.

In the kinetic presentation, `T<=exp(18N^3)(13/2)^(6N^3)K`.
In the potential presentation,
`T<=lambda_0^(3N^3)exp(18N^3)(13/2)^(6N^3)vI`.
Operator monotonicity of the logarithm, its positive regularization
and form limit, and (3) consequently give

\[
\boxed{\begin{aligned}
\left\langle-\log(K_e/\lambda_0)\right\rangle_{
                       \mathrm{thermal,kinetic}}
&\le\frac13\left[
 \frac{39}{2}+6\log\frac{13}{2}+3\log1536+\frac92\log\beta
 +\frac{49+3\log36864+9\log\beta}{35}\right],\\
\left\langle1-\tfrac12\operatorname{tr}U_p\right\rangle_{
                       \mathrm{thermal,potential}}
&\le\frac1{3\beta}\left[
 \frac{39}{2}+6\log\frac{13}{2}+3\log1536+\frac92\log\beta
 +\frac{49+3\log36864+9\log\beta}{35}\right].
\end{aligned}}                                                     \tag{4}
\]

The full thermal state has spatial translation and cubic symmetry;
the respective sums have exactly `3N^3` links and plaquettes. This
justifies division by `3N^3`; `N-1>=35` is the only period estimate.

The first right side of(4) has derivative `111/(70 beta)`.
At `beta=128`, the strict bounds
`log(13/2)<2`, `log1536<8`, `log36864<11`, `log128<5`
make it smaller than `82/3`. Its ratio to `beta` is decreasing:
the expression itself exceeds `13/2>111/70`. Hence, for every
`beta>=128`, the kinetic moment is less than `beta/4`, and the
potential plaquette deficit is less than `1/4`.

## 2. Weighted polar comparison in the actual thermal density

Write the full factor `K^(1/2)sqrt(v)L` as its polar unitary times its
positive absolute value. In this section only, `X` denotes that factor,
`U` its unitary, and `S=|X|`; thus `S^2` is the potential transfer.
These are full operators, with no alteration of the underlying fields.
At fixed finite volume the multiplication factor is bounded and
invertible, while `K` is positive, injective and trace class. The polar
unitary is therefore defined on the complete kinematic space and is
gauge equivariant.

Let `V_h` be an ordinary constant one-link left Haar translation by
`exp(h T_k)`. It commutes with the **entire** product `K`.
Denote full Haar conjugates by the subscript `h`. The exact increments
are `X_h-X=XR=X_hR_h`, where the two bounded relative multiplication
operators are

\[
\begin{aligned}
R&=(\sqrt vL)^{-1}
       [V_h\sqrt vL V_h^\dagger-\sqrt vL],\\
R_h&=(V_h\sqrt vL V_h^\dagger)^{-1}
       [V_h\sqrt vL V_h^\dagger-\sqrt vL].
\end{aligned}
\]

The one-bond version of [the complete density derivative][density],
equations(3), (6), (7), gives `||L^(-1) partial_e L||<=12`.
The four incident spatial plaquettes have
`|partial_e(tr U_p/2)|<=1/2`; therefore
`|partial_e log v|/2<=beta`. Integration along the full Haar flow gives

\[
\|R\|,\ \|R_h\|\le e^{(\beta+12)|h|}-1.                \tag{5}
\]

The exact polar Sylvester equation is

\[
S_h(I-U_h^\dagger U)+(I-U_h^\dagger U)S
       =S_hR_h-R^\dagger S.                              \tag{6}
\]

For a positive trace-class density commuting with `S`, use complete
eigenbases of `S_h` on the left and `S` and that density on the right.
Each matrix element in(6) is the difference of the corresponding
relative entries with scalar weights `s_h/(s_h+s)` and `s/(s_h+s)`.
Convexity of the squared absolute value followed by the complete column
sum proves

\[
\|(U_h-U)\rho^{1/2}\|_2^2
\le(\|R_h\|^2+\|R\|^2)\operatorname{Tr}\rho,
\qquad [\rho,S]=0.                                      \tag{7}
\]

All positive eigenvalues and every degeneracy are retained. The
inequality uses weighted Hilbert--Schmidt norms; no uniform operator-norm
Lipschitz theorem for the polar factor is claimed.

The original physical thermal density is `S^(2N)/Z_N` on the full
physical space. As a family of physical columns in the kinematic space,
it commutes with `S`, so (7) applies. The Haar-translated columns may
be charged; their norms are taken in the complete kinematic space.
The gauge-equivariant polar unitary carries the entire physical thermal
density to the kinetic thermal density.

Use `V_hU-UV_h=V_h(U-U_{-h})` and apply(7) at the negative shift in
the original thermal weight. The triangle inequality gives, for each
color,

\[
\|(V_h-I)\rho_{\mathrm{potential}}^{1/2}\|_2
\le\|(V_h-I)\rho_{\mathrm{kinetic}}^{1/2}\|_2
           +\sqrt2\,[e^{(\beta+12)|h|}-1].               \tag{8}
\]

This placement is essential: applying(7) to a translated density without
also changing its commuting positive factor would be unjustified.
An arbitrary current density need not commute with `S`, so(8) is not
asserted for the Ward current.

## 3. A complete thermal translation bound

The full-spectrum proof in [the bounded Haar theorem][haar], equation(3),
also gives, for `0<h<=1/beta`,

\[
\|(V_h-I)\psi\|^2
 \le3h\langle\psi,-\log(K_e/\lambda_0)\psi\rangle.        \tag{9}
\]

For `j<=beta`, the spectral ratio is at most `3 beta h^2/2<=3h/2`.
For `j>=beta`, it is at most
`(3/(2j))min(4,h^2j^2)<=3h`, with equality of the two elementary
branches at `j=2/h`. Thus(9) keeps every arbitrarily high representation.

Choose exactly `h=1/(32 beta)`. Sum all three colors before the
triangle inequality in(8), and use(4). The normalized direct-sum
norm of the three potential thermal translation differences is at most

\[
\begin{aligned}
\left[\sum_{k=1}^3
 \|(V_h^{\,k}-I)\rho_{\mathrm{potential}}^{1/2}\|_2^2
 \right]^{1/2}
&\le\frac3{2\sqrt{32}}
 +\sqrt6\left[e^{35/1024}-1\right]\\
&\le\frac{15}{56}+\frac{175}{1978}<\frac38.              \tag{10}
\end{aligned}
\]

Here `beta>=128` gives `(beta+12)h<=35/1024`;
`sqrt2>=7/5`, `sqrt6<=5/2`, and
`e^x-1<=x/(1-x)` for `0<=x<1` give the rational line.

## 4. Vary one leaf of the complete original clover

Fix the original positive `(i,j)` leaf
`U_i(x)U_j(x+i)U_i(x+j)^(-1)U_j(x)^(-1)`.
Use the ordinary constant translation on `e=(x+j,i)` from(10).
Conjugate the **entire four-leaf clover** by `U_j(x)^(-1)` so that
it is based at `x+j`. This exact adjoint rotation preserves its full
color square. The conjugating link is independent of the varied link.
Only the displayed positive leaf contains `e`; after this conjugation
it is right multiplied by `exp(-h T_k)`. Every other leaf remains.

If `Q` is this full transported leaf, the exact trace variation is

\[
\operatorname{tr}(T_kQ)\ \longmapsto\
\cos(h/2)\operatorname{tr}(T_kQ)
             +\sin(h/2)\tfrac12\operatorname{tr}Q.       \tag{11}
\]

The original clover component is minus one half the sum of all four
such leaf traces. Its change consequently has absolute value at most
`sin(h/4)`. Gauge invariance makes each uncontracted transported
leaf trace have zero thermal expectation. Summing all three colors,
the main expected clover difference is therefore
`-(3/2)sin(h/2)<tr Q/2>`.

The commutator equals this multiplier difference times the translation.
Replacing that last translation by the identity costs at most
`sqrt3 sin(h/4)` times the complete norm in(10). Since the plaquette
expectation is at least `3/4`, and that norm is at most `3/8`,
`sin(h/2)>=h/3` and `sqrt3 sin(h/4)<=h/2` give the lower bound
`3h/16` on the magnitude of the summed commutator expectation.

For each real clover multiplier and any unitary translation, subtracting
the identity in both commutator terms gives

\[
|\langle[V_h^{\,k},F_{ij}^k]\rangle|
\le2\|(V_h^{\,k}-I)\rho^{1/2}\|_2
       \|F_{ij}^k\rho^{1/2}\|_2.
\]

This holds for complete physical column families, including the charged
daughters. Sum the three colors before Cauchy. Equations(10)--(11) yield

\[
\frac{3h}{16}
\le 2\cdot\frac38
       \left[\sum_k\langle(F_{ij}^k)^2\rangle\right]^{1/2},
\qquad
\sum_k\langle(F_{ij}^k)^2\rangle
\ge\frac{h^2}{16}=\frac1{16384\beta^2}.                  \tag{12}
\]

The local color rotation cancels from the sum of squares. Thus(12)
is the actual original potential thermal clover bound, with all four
leaves and their full interference retained.

## 5. Complete magnetic contact and exact scope

The full four-output CAR identity from [the magnetic contraction][car],
equations(6)--(7), is

\[
\sum_a(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a
=2\sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\,I
\ge\frac4{13}\sum_{x,i<j,k}(F_{ij}^k(x))^2I.             \tag{13}
\]

Its matrix inverse retains every offsite and off-diagonal color entry.
Insert(12) for all `3N^3` spatial clovers in the **same** potential
thermal trace. This proves the second line of(1), since
`(4/13)*3/16384=3/53248`.

The inherited identity `T_(chi^B_a)=T widehat(chi^B)_a T` identifies
this trace as the separation-zero endpoint of the original complete
magnetic two-arc mark. All source contacts, the original signed
normalization and the physical trace are preserved.

On the prescribed family `beta=4 log N`, this theorem applies when
`log N>=32`. It establishes neither a separated-current lower bound nor
the folded electric--magnetic residual estimate. A current density
does not in general commute with the positive polar factor required
in(7). No such extension, original Ward numerator sign, mass root,
atomic gate closure or score increment is claimed.

The adjacent exact verifier checks the weighted polar and thermal
placement identities on all 64 Fock occupations of a noncommuting
two-point gauge fixture; it also retains all original four-leaf
clovers and all four spinor by three adjoint-color source positions
in its link-variation test. These algebra fixtures do not approximate
an interacting gauge integral. The arguments above prove the full
representation and thermal-volume bounds.

[moments]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/negative_mass_actual_current_moments.md
[car]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/original_color_fermion_contraction.md
[density]: complete_car_density_connection.md
[haar]: bounded_haar_translation.md
