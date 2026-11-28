# Exact link commutator form of the complete temporal clover

28 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/acceptance_audit.
Original Wilson–Majorana B08.3; Issue 149, task `cliff40-15`.
Scientific input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`.

This is an exact operator calculation for the original source, not
an integrated endpoint-sign or mass-existence theorem. The prior
temporal-clover primitive and coherent map are imported. The conversion
to link commutators and the complete product-rule remainder are the
calculations below. The later complete color-trace reduction is attributed
separately where used. No review by this author is offered as independent
acceptance of this author's calculation.

## 1. Original operators and domains

Use the original full multiplication \(M_g=(vF_\kappa)^{1/2}\),
positive Wilson convolution \(K\), and canonical transfer

\[
T=(2\kappa)^{-6N^3}M_gKM_g,\qquad
\kappa=\frac1{2(m+4)},\qquad \beta=4/g^2>0.
\tag{1}
\]

The exact canonical coherent source map is the one in the input
source theorem, equation (8). Its normalized local source is

\[
\widehat\lambda^j_\kappa(x)
=F_\kappa^{-1/2}F_\kappa[\lambda^j(x)]F_\kappa^{-1/2}.
\tag{2}
\]

This keeps all four original spinor outputs. In particular the
canonical annihilation rows have source \(cF_\kappa\), whereas the
creation rows have source \(F_\kappa c^\dagger\), with the original
two-spinor antisymmetric tensor converting the creation rows to the
upper Majorana rows. These different orders are retained.

Whenever \(U_e\) or \(U_b\) occurs beside an operator, it means
multiplication by that entire original fundamental link matrix.
The fundamental trace below contracts its two matrix indices; it does
not introduce a new field or discard an original degree of freedom.
The operators initially act on the complete original kinematic gauge
and Fock space. Each individually charged link multiplication need not
preserve the physical subspace. Only the fully contracted original
current is subsequently restricted to the original physical space.

The identities can first be read on smooth full-Fock gauge sections.
All expressions containing differentiated Wilson kernels extend to
bounded operators because those kernels are smooth on the compact
link group. No inverse transfer operator is needed.

## 2. The normalized complete temporal mark

The exact original temporal-clover source is

\[
T_{\chi^E}
=\frac{(2\kappa)^{-12N^3}}{\beta}M_gK
\sum_{x,i,j}\gamma_0\gamma_i
\{D_i^j,vF_\kappa[\lambda^j(x)]\}
KM_g,
\qquad
D_i^j=L_e^j+R_b^j.
\tag{3}
\]

Here \(e=(x,i)\), \(b=(x-e_i,i)\), and \(i\) runs over all three
spatial directions. The braces mean the sum of the two ordered
compositions. They include the derivative of the complete coefficient.
Equation (3), including its four clover leaves, both coherent
orderings, and full density derivative, is the imported physical
temporal-clover identity.

For any of these skew Haar derivatives, the scalar \(v\) satisfies
the exact composition identity

\[
\boxed{
M_g^{-1}\{D_i^j,vF_\kappa[\lambda^j(x)]\}M_g^{-1}
=
F_\kappa^{-1/2}
\{D_i^j,F_\kappa[\lambda^j(x)]\}
F_\kappa^{-1/2}.}
\tag{4}
\]

Indeed \(M_g^{-1}=v^{-1/2}F_\kappa^{-1/2}\).
Expanding the left side as differential operators, differentiation of
the rightmost \(v^{-1/2}\) contributes
\(-v^{-1}D_i^jv\) times the source coefficient, while differentiation
of the middle \(v\) contributes \(+v^{-1}D_i^jv\) times the identical
coefficient. They cancel exactly. The derivative of \(F_\kappa\) and
the derivative of its source remain.

Thus the full normalized expression is

\[
\boxed{
T_{\chi^E}
=\frac1\beta T
\sum_{x,i,j}\gamma_0\gamma_i
F_\kappa^{-1/2}
\{D_i^j,F_\kappa[\lambda^j(x)]\}
F_\kappa^{-1/2}T.}
\tag{5}
\]

For example, applying the original annihilation ordering in (2) gives
the exact middle expression

\[
(F_\kappa^{-1/2}cF_\kappa^{1/2})
\left(
F_\kappa^{-1/2}D_i^jF_\kappa^{1/2}
+
F_\kappa^{1/2}D_i^jF_\kappa^{-1/2}
\right).
\tag{6}
\]

For the original creation ordering the same parentheses stand to the
left of \(F_\kappa^{1/2}c^\dagger F_\kappa^{-1/2}\). The parentheses
are

\[
2D_i^j+
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-
[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}.
\tag{7}
\]

Consequently the scalar spatial gauge-weight derivative disappears,
but the entire fermionic connection survives. Deleting the last two
terms in (7) would change the original source, including its induced
cubic coefficients.

## 3. Direct differentiation of the original Wilson convolution

For one spatial bond the complete Wilson convolution kernel is

\[
K(U,V)=\exp\!\left[-\beta+
\frac\beta2\operatorname{tr}_{\mathbf2}(U^{-1}V)\right].
\tag{8}
\]

All other bond kernels multiply it unchanged. With the original
\(T_j=-i\sigma_j/2\), left differentiation gives

\[
L^j_U K(U,V)
=-\frac\beta2
 \operatorname{tr}_{\mathbf2}(T_jVU^{-1})K(U,V).
\]

For every complete \(SU(2)\) matrix,
\(\operatorname{tr}_{\mathbf2}(T_jQ^{-1})
=-\operatorname{tr}_{\mathbf2}(T_jQ)\).
Therefore

\[
\frac1\beta L^j K
=\frac12\operatorname{tr}_{\mathbf2}
  \bigl(T_j[U,K]U^{-1}\bigr).
\tag{9}
\]

The corresponding right derivative is

\[
\frac1\beta R^j K
=-\frac12\operatorname{tr}_{\mathbf2}
  \bigl(T_j[U^{-1},K]U\bigr).
\tag{10}
\]

The signs in (9)–(10) agree with the four temporal plaquettes in the
pinned temporal-clover source: future outgoing \(V_eU_e^{-1}\),
past outgoing \(U_eW_e^{-1}\), past incoming \(W_b^{-1}U_b\), and
future incoming \(U_b^{-1}V_b\).

Every entry of a fundamental link multiplication commutes with \(M_g\):
both are multiplications in the original gauge coordinates, and the
fundamental matrix index is distinct from the complete Fock index.
Consequently (9)–(10) give

\[
\boxed{
\frac{(2\kappa)^{-6N^3}}\beta M_gD_i^jKM_g
=
\frac12\operatorname{tr}_{\mathbf2}
\left[
T_j\bigl([U_e,T]U_e^{-1}
        -[U_b^{-1},T]U_b\bigr)
\right].}
\tag{11}
\]

This is an identity of the actual full transfer, not a continuum
replacement for its generator.

## 4. The complete electric mark through link commutators

The derivatives commute with \(K\). The identity
\(vF_\kappa[\lambda]=M_g\widehat\lambda_\kappa M_g\)
then rewrites the two terms of (3), separately, as the product of
(11) with \(\widehat\lambda_\kappa T\), and as
\(T\widehat\lambda_\kappa\) with (11). Hence

\[
\boxed{\begin{aligned}
T_{\chi^E}
=\frac12\sum_{x,i,j}\gamma_0\gamma_i
\operatorname{tr}_{\mathbf2}\Big[
T_j\Big(&
([U_e,T]U_e^{-1}-[U_b^{-1},T]U_b)
   \widehat\lambda^j_\kappa(x)T\\
&+T\widehat\lambda^j_\kappa(x)
([U_e,T]U_e^{-1}-[U_b^{-1},T]U_b)
\Big)\Big].
\end{aligned}}
\tag{12}
\]

All original spinor outputs remain free. The sums contain every site,
all incoming and outgoing bonds, all three spatial directions, and all
three colors. Taking a full physical thermal trace retains the original
Majorana ordering and temporal sign.

The gauge-coordinate link multiplication commutes entrywise with the
complete local source (2). For either \(U_e\) or \(U_b^{-1}\), direct
ordered multiplication therefore gives

\[
\boxed{\begin{aligned}
&[U,T]U^{-1}\widehat\lambda_\kappa T
 +T\widehat\lambda_\kappa[U,T]U^{-1}\\
&\quad=
[U,T\widehat\lambda_\kappa T]U^{-1}
+[U,T]\widehat\lambda_\kappa[U^{-1},T]\\
&\quad=
[U,T\widehat\lambda_\kappa T]U^{-1}
-(UTU^{-1}-T)\widehat\lambda_\kappa(UTU^{-1}-T).
\end{aligned}}
\tag{13}
\]

The last equality uses only \(U^{-1}U=I\).
The coordinating author independently supplied that last form during
this derivation. Formula (13) is the full discrete product rule.
Its quadratic term has no sign as an odd spinor mark and cannot be
discarded.

## 5. A complete kinetic Dirichlet estimate

On one link, the positive convolution eigenvalue at the original
\(SU(2)\) label \(l=0,1,2,\ldots\) is

\[
\lambda_l(\beta)=\frac{2e^{-\beta}I_{l+1}(\beta)}{\beta}.
\tag{14}
\]

These kinetic eigenvalues are distinct from the full physical transfer
eigenvalues used in the thermal spectral formulas. Every kinetic
representation and all its magnetic labels are retained.

Multiplication by a complete fundamental link has both allowed
neighboring channels \(l\mapsto l+1\) and \(l\mapsto l-1\), the latter
absent only at \(l=0\). Positivity and strict decrease of the Bessel
sequence, together with

\[
I_l(\beta)-I_{l+2}(\beta)
=\frac{2(l+1)}\beta I_{l+1}(\beta),
\]

give for either allowed channel

\[
\frac{|\lambda_{l\pm1}-\lambda_l|}
{\sqrt{\lambda_{l\pm1}\lambda_l}}
\le\frac{2(l+2)}\beta.
\tag{15}
\]

The complete \(+\) branch and the complete \(-\) branch are contractions
before their scalar weights: multiplication by \(U\) is unitary, and
orthogonality of the full representations applies to their respective
outputs. Applying the triangle inequality to both branches proves

\[
\boxed{
\|K^{-1/2}[U,K]K^{-1/2}f\|
\le\frac4\beta
\|(\sqrt{I+4\,\mathrm{Casimir}}+I)f\|.}
\tag{16}
\]

The Casimir is the original positive sum of minus the three squared
left Haar generators on that bond. Its displayed square root has
eigenvalue \(l+1\). Formula (16) first holds on the dense space of
finite gauge polynomials with every Fock coefficient retained and
extends as a form estimate. This test domain is not a replacement
physical regulator. No inverse of the full physical transfer is
applied.

Congruence with the exact \(M_g\) gives the following direct bound
for full gauge/Fock sections \(f,g\):

\[
\boxed{\begin{aligned}
|\langle f,[U,T]g\rangle|
\le\frac4\beta\,
\langle f,Tf\rangle^{1/2}
\Big[
(2\kappa)^{-6N^3}
\langle M_gg,\,
K(\sqrt{I+4\,\mathrm{Casimir}}+I)^2M_gg\rangle
\Big]^{1/2}.
\end{aligned}}
\tag{17}
\]

Both sides use the actual unchanged transfer and its complete local
electric-energy form. This bound requires no physical spectral gap.

The complete positive transfer cannot remove the Casimir weight in
(16)–(17). At fixed \(\beta\), the recurrence implies
\(I_l/I_{l+1}>2(l+1)/\beta\), which is unbounded as \(l\) runs through
the original complete representation set. Thus an alleged uniform
relative operator bound independent of the electric label would not
follow from these exact convolution coefficients.

## 6. Complete scalar and vector parts of the conjugated difference

Differentiate only the factor of K on bond e, keeping every other link
factor and the original source fixed. The notation
\(\partial_\beta^{(e)}K\) denotes precisely that one-factor derivative.
The complete fundamental matrix identity underlying (9) gives

\[
\boxed{\begin{aligned}
U_eKU_e^{-1}-K
&=(\partial_\beta^{(e)}K)I_2
 -\frac4\beta\sum_jT_jL_e^jK,\\
U_b^{-1}KU_b-K
&=(\partial_\beta^{(b)}K)I_2
 +\frac4\beta\sum_jT_jR_b^jK.
\end{aligned}}
\tag{18}
\]

The scalar part of the first kernel is
\([\operatorname{tr}_2(U_e^{-1}V_e)/2-1]K(U,V)\).
The vector part is exactly fixed by (9); (10) fixes the incoming sign.
The parallel author /root/ward_mass supplied this scalar/vector
decomposition, which was independently checked here. It differentiates
one kinetic factor, not the common coupling of the entire model.

With the original left and right flows, applying their brackets to the
entire link matrix fixes

\[
[L^j,L^k]=-\sum_\ell\epsilon_{jk\ell}L^\ell,
\qquad
[R^j,R^k]=\sum_\ell\epsilon_{jk\ell}R^\ell.
\tag{19}
\]

Every term of (18) commutes with K and the same link Casimir. On the
complete original label l, differentiating (14) gives

\[
\partial_\beta\log\lambda_l
=\frac{I_{l+2}(\beta)}{I_{l+1}(\beta)}-1+\frac l\beta.
\tag{20}
\]

Coupling the entire two-position fundamental matrix with the complete
left representation gives the two eigenvalues of
\(-4\sum_jT_jL^j/\beta\):

\[
-\frac l\beta,\qquad \frac{l+2}\beta.
\tag{21}
\]

The second is absent only at l=0. Combining (20)–(21), the exact
relative conjugated difference in (18) has both eigenvalues

\[
\frac{\lambda_{l+1}}{\lambda_l}-1,
\qquad
\frac{\lambda_{l-1}}{\lambda_l}-1\quad(l\ge1).
\tag{22}
\]

All magnetic labels in each coupled representation remain. The first
value is strictly negative and the second strictly positive.
The recurrence gives
\(\lambda_{l-1}/\lambda_l-1<2(l+1)/\beta\).
For the first value, the complete Bessel-ratio lower bound proved in
the sibling kinetic theorem gives
\(1-I_{l+2}/I_{l+1}<(l+2)/\beta\le2(l+1)/\beta\).
Consequently the following complete form bound holds:

\[
\boxed{
\left|K^{-1/2}(U_eKU_e^{-1}-K)K^{-1/2}\right|
\le\frac2\beta\sqrt{I+4\,\mathrm{Casimir}_e}\otimes I_2.}
\tag{23}
\]

Here the absolute value is the positive absolute value of the full
self-adjoint relative operator. The incoming expression obeys the same
bound in its original right frame. Both sides first act on the full
polynomial core and then as the associated closed forms. The full set
of representations is used; no finite representation regulator enters.
Equations (21)–(23) were independently checked by /root/ward_mass.

Between the two factors (18) in the full quadratic remainder stands
exactly \(vF_\kappa[\lambda^j(x)]\). It does not commute with the
Haar generators. In particular (23) is not a rule for replacing that
complete source-weighted form by a vacuum Casimir moment.

## 7. Exact thermal placement of the Dirichlet supplier

The already existing kinetic-centered transfer is the full operator

\[
(2\kappa)^{-6N^3}K^{1/2}vF_\kappa K^{1/2}.
\tag{24}
\]

Its nonzero spectrum and the original physical
partition are the same. Complete factor composition, without an
inverse transfer, gives

\[
\boxed{\begin{aligned}
&\frac{(2\kappa)^{-6N^3}}{Z_N}
\operatorname{Tr}_{\rm physical}
\left[
T^{N-1}M_gK
(\sqrt{I+4\,\mathrm{Casimir}}+I)^2M_g
\right]\\
&\qquad=
\frac1{Z_N}\operatorname{Tr}_{\rm physical}
\left[
\bigl[(2\kappa)^{-6N^3}K^{1/2}vF_\kappa K^{1/2}\bigr]^{N}
(\sqrt{I+4\,\mathrm{Casimir}}+I)^2
\right].
\end{aligned}}
\tag{25}
\]

This is the full period-\(N\) positive thermal Dirichlet moment. It
introduces no different-period partition ratio. The scalar Casimir
commutes with the original gauge constraint, so the physical trace
in (25) is legitimate.

The already published electric-moment theorem can bound (25) at its
stated signed mass and coupling parameters. Such an absolute moment
bound is not yet an estimate relative to the actual mixed current.

In the quadratic term in (13), the complete local
\(\widehat\lambda_\kappa(U)\) lies between the two commutators.
Its gauge derivatives do not vanish. Also the individual link
multiplications access charged intermediate transfer sectors before
the full original color contraction. One cannot commute the Casimir
through this source, multiply two normalized state moments as if
they were a norm inequality, or replace the full kinematic transfer
inside those charged intermediate factors by its physical restriction.
Those operations would omit terms or alter the retained law.

Accordingly (17), (23), and (25) provide an actual Dirichlet supplier for each
commutator, while control of the entire quadratic source term relative
to the original complete current still requires its full source-weighted
Dirichlet form. No such relative-current estimate, ordered numerator
sign, or original tuned mass is claimed here.

## 8. Exact first-order color reduction of the complete current

The distinct calculation in
`../ward_mass/complete_color_traced_remainder.md`, equations (5)–(10),
uses (18)–(19) and the full fundamental trace. The scalar-scalar part
has zero color trace. In the vector-vector part, the antisymmetric
color contraction turns the two Haar derivatives on the test section
into their exact bracket. Derivatives of the entire intervening
source remain. Combining that separately authored identity with (13)
gives the complete current equation

\[
\begin{aligned}
\left(1+\frac1\beta\right)T_{\chi^E}
={}&\frac12\sum_{x,i,j}\gamma_0\gamma_i
\operatorname{tr}_2\Bigl[T_j\bigl(
[U_e,T\widehat\lambda^j_\kappa(x)T]U_e^{-1}
-[U_b^{-1},T\widehat\lambda^j_\kappa(x)T]U_b
\bigr)\Bigr]\\
&+\frac{(2\kappa)^{-12N^3}}{\beta^2}M_gK
\sum_{x,i,j}\gamma_0\gamma_i
[L_e^j+R_b^j,vF_\kappa[\lambda^j(x)]]KM_g\\
&-\frac{(2\kappa)^{-12N^3}}\beta M_g
\sum_{x,i,j}\gamma_0\gamma_i\Bigl[
(\partial_\beta^{(e)}K)vF_\kappa[\lambda^j(x)]L_e^jK
+L_e^jK vF_\kappa[\lambda^j(x)](\partial_\beta^{(e)}K)\\
&\hspace{38mm}
+(\partial_\beta^{(b)}K)vF_\kappa[\lambda^j(x)]R_b^jK
+R_b^jK vF_\kappa[\lambda^j(x)](\partial_\beta^{(b)}K)
\Bigr]M_g\\
&+\frac{2(2\kappa)^{-12N^3}}{\beta^2}M_gK
\sum_{x,i,j,k,\ell}\gamma_0\gamma_i\epsilon_{k\ell j}
\Bigl(
[L_e^k,vF_\kappa[\lambda^j(x)]]L_e^\ell
-[R_b^k,vF_\kappa[\lambda^j(x)]]R_b^\ell
\Bigr)KM_g.
\end{aligned}
\tag{26}
\]

Every original current site, incident link, direction, color, open
spinor position, kinetic factor, and complete source derivative occurs
in (26). It applies to the original physical thermal word after the
displayed full gauge-invariant contraction. The coefficient on the
left comes from the exact term \(-\beta^{-1}T_{\chi^E}\) in the
quadratic remainder. Neither that coefficient nor the disappearance
of the symmetric second-order Haar derivative bounds the retained
marked terms relative to the original mixed current.

The derivative of \(vF_\kappa[\lambda]\) includes the original
spatial gauge force, full fermionic density derivative, and coherent
source derivative. The one-bond kinetic score is unbounded over the
complete representation family. Thus (26) is a concrete exact
operator identity; it does not orient the original numerator or give
the required strict residual inequality.

## Sources and verification status

The original normalization, coherent map, and temporal clover are:

- `n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/source_transfer_theorem.md`, equations (3), (8), (9), and the positive transfer construction.
- `n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/shape/inputs/full_physical_chi_faithfulness.md`, equations (3)–(4).
- `n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/temporal_clover_sources.md`, section 1, especially the exact four temporal plaquettes and equation (1).
- `n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/inputs/polynomial_full_current_response.md`, equations (9), (14), and (15). The one-density commutator primitive there is an imported result, not a new claim.

The last two sources were downloaded byte-for-byte at the input commit
and placed in `inputs/`. The separate agent /root/ward_mass independently
reviewed the exact composition cancellation, link-kernel signs, product
rule, complete Dirichlet bound, relative conjugated difference, and
same-period trace placement. Its Bessel proof and exact complete-color
remainder calculation are separately attributed and frozen in its
directory. Executed checks of those distinct calculations are recorded
in their own certificates and the review receipts here. This authored
operator proof makes no additional finite-check count and requests no
score change.

