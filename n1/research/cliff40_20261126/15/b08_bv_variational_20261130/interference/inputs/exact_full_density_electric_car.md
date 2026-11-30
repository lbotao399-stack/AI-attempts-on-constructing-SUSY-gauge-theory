# Exact full-density electric source norm and its contacts

29 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/current_margin_audit`.
Input PR #233, `b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b`,
tree `7938aede45f4573d44e70b93839ba2247a109e24`.

The complete normalized electric source has an exact scalar
four-spinor square. Its scalar is the full spatial quadratic form of
the original \(B_m^{-1}\). Both coherent orders and every spatial
and color cross term are retained. This yields a sharp bound uniform
in the number of sites. It also gives an exact bound in the actual
current state when the source acts by multiplication at that cut.
The physical boundary kernel has three gauge arguments; that latter
statement does not replace its required ordered thermal sewing.

**Attribution.** The author pursued the full-density canonical
anticommutation estimate and first obtained the upper bound dual to
the inherited commutator anchor. `/root/staple_tensor_extension`
identified that the two relevant blocks of the complete conjugation
matrix are exactly \(B_m^{-1}\) and \(B_m^{-T}\). The author
independently checked this block identity and derived the sharp
source square and contact statements below. The coordinating author
`/root` independently checked the block calculation and supplied the
complete boundary coefficient estimate used in section 5. Distinct
scientific review is recorded separately; these are internal AI
contributions.

## 1. The original complete coherent source

Keep

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The canonical density and original spatial matrix are those of
[the full source theorem](inputs/source_transfer_theorem.md),
sections 1--3, and
[the canonical thermal normalization](inputs/thermal_response.md),
section 1. On all \(6N^3\) coherent fermion modes they are

\[
\begin{aligned}
F_m^{\mathrm{can}}
&=e^{-c^TA_{\mathrm{can}}c/2}
\det B_m\,\Gamma(B_m^{-1})
e^{-c^\dagger A_{\mathrm{can}}^\dagger(c^\dagger)^T/2},\\
B_m&=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),\\
(1+m)I&\preceq B_m\preceq(m+7)I.
\end{aligned}
\tag{2}
\]

The spatial shifts in (2) are the original real adjoint transports.
\(B_m\) acts as the identity on the two coherent spinor entries.
\(\Gamma\) includes all exterior powers, and every occupation
state is retained. The pairing matrix in (2) is unchanged.

Use the original hat for the normalized source map,

\[
\widehat{\mathcal O}
=(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\mathcal O]
(F_m^{\mathrm{can}})^{-1/2}.
\tag{3}
\]

The exact coherent orders give

\[
\widehat\psi=(F_m^{\mathrm{can}})^{-1/2}c
(F_m^{\mathrm{can}})^{1/2},\qquad
\widehat{\bar\psi}=(F_m^{\mathrm{can}})^{1/2}c^\dagger
(F_m^{\mathrm{can}})^{-1/2}=\widehat\psi^\dagger.
\tag{4}
\]

These have the original canonical Majorana normalization: the
hopping-source factors \((2\kappa)^{-1/2}\) cancel the original
field change \(\lambda=\sqrt{2\kappa}\,\chi\), as checked in
[the corrected complete anchor](inputs/complete_electric_commutator_anchor.md),
equations (4)--(5). The matrix inverted in (3) is the strictly positive
one-slice canonical density. No many-time Pfaffian is divided out.

## 2. Exact anticommutation metric, with the full pairing retained

The inherited matrix \(S\) represents conjugation by the complete
positive density on the column of all annihilation and creation
operators. The source theorem, equation (13), gives exactly

\[
S=\begin{pmatrix}
B_m+A_{\mathrm{can}}^\dagger B_m^{-T}A_{\mathrm{can}}
&A_{\mathrm{can}}^\dagger B_m^{-T}\\
B_m^{-T}A_{\mathrm{can}}&B_m^{-T}
\end{pmatrix}.
\tag{5}
\]

Multiplying the three triangular factors in their original order,
or multiplying the following two full block matrices, gives

\[
\boxed{
S^{-1}=\begin{pmatrix}
B_m^{-1}&-B_m^{-1}A_{\mathrm{can}}^\dagger\\
-A_{\mathrm{can}}B_m^{-1}
&B_m^T+A_{\mathrm{can}}B_m^{-1}A_{\mathrm{can}}^\dagger
\end{pmatrix}.}
\tag{6}
\]

The transpose in the creation block remains. The complete
conjugation map is positive and selfadjoint in the Hilbert--Schmidt
inner product on linear fermion operators; the annihilation and
creation basis has a common Hilbert--Schmidt norm. Thus the two
half-conjugations in (4) act by the entire \(S^{-1/2}\) and
\(S^{1/2}\), respectively, with their original different orders.

The canonical anticommutator of a linear fermion and the adjoint of
another is the Euclidean inner product of their complete coefficient
rows times the identity. Equations (4)--(6) therefore prove, with
indices ranging over every original coherent mode,

\[
\boxed{\begin{aligned}
\{\widehat\psi_r,\widehat\psi_s\}&=0,
&\{\widehat{\bar\psi}_r,\widehat{\bar\psi}_s\}&=0,\\
\{\widehat\psi_r,\widehat{\bar\psi}_s\}
&=(B_m^{-1})_{rs}I.
\end{aligned}}
\tag{7}
\]

The first two equalities also follow directly by conjugating the
original same-order anticommutators. The last equality is exactly
the annihilation block of \(S^{-1}\), or the transpose of the
creation block of \(S\). The pairing matrix cancels in this metric.
It remains in both full operators (4), in the density (2), and in
every original source and transfer.

## 3. The complete electric four-spinor square

For this calculation \(h_i^j(x)\) denotes the **entire real scalar
coefficient** of the original electric linear source at fixed gauge
arguments. All sites, directions and colors occur. In section 5 it
is precisely the signed sum of the two original endpoint boundary
coefficients, with both kernel legs retained. No coefficient is
selected or assigned a surrogate value.

Use the inherited temporal-diagonal coherent frame and the full
Majorana column \((\epsilon\bar\psi^T,\psi)^T\). The corrected
anchor, equations (5a)--(7), proves the pointwise closure

\[
\left(\widehat{
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x)\lambda^j(x)}_a
\right)^\dagger
=(C\gamma_0)_{ab}
\widehat{
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x)\lambda^j(x)}_b,
\quad (C\gamma_0)^\dagger(C\gamma_0)=I_4.
\tag{8}
\]

The proof uses only that the displayed coefficients are real, so it
applies to the complete boundary coefficients. The pointwise sign
in (8) is positive; the full differentiated temporal mark has its
inherited negative sign because Haar derivatives are skew adjoint.
No phase or source convention is changed.

For any complete four-row linear fermion source satisfying (8), the
sum of \(\widehat{\mathcal O}_a\widehat{\mathcal O}_a^\dagger\)
equals the sum of
\(\widehat{\mathcal O}_a^\dagger\widehat{\mathcal O}_a\).
Their sum is the total canonical coefficient-row norm square times
the identity, by the full anticommutator. Hence each is one half
that scalar.

Here \(\gamma_0\gamma_i\) swaps the two original coherent output
blocks. The annihilation and creation rows consequently occupy
disjoint output blocks. Equation (7) and the full two-spinor trace
\(\operatorname{tr}(\sigma_i\sigma_k)=2\delta_{ik}\)
give a coefficient-row square \(2\sum_i h_i^TB_m^{-1}h_i\)
from each block. This yields the exact original-source identity

\[
\boxed{\begin{aligned}
&\sum_a
\left(\widehat{
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x)\lambda^j(x)}_a
\right)^\dagger
\widehat{
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x)\lambda^j(x)}_a\\
&\qquad=
2\sum_{i,x,y,j,k}
h_i^j(x)(B_m^{-1})_{xj,yk}h_i^k(y)\,I.
\end{aligned}}
\tag{9}
\]

The inverse in (9) is the original spatial/color matrix; its trivial
two-spinor identity has already been contracted by the stated trace.
The sums over \(x,y,j,k\) retain every off-diagonal spatial and
color entry. Those scalar cross terms do **not** disappear from the
interacting coefficient form. It is the full operator-valued
fermionic part that cancels by (8). No electric-magnetic mixed
physical center is assigned zero.

The complete positive matrix bounds (2) now imply

\[
\boxed{\begin{aligned}
\frac{2}{m+7}\sum_{x,i,j}|h_i^j(x)|^2I
\preceq{}&
\sum_a
\left(\widehat{
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x)\lambda^j(x)}_a
\right)^\dagger
\widehat{
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x)\lambda^j(x)}_a\\
\preceq{}&\frac{2}{1+m}\sum_{x,i,j}|h_i^j(x)|^2I.
\end{aligned}}
\tag{10}
\]

The constants in (10) have no spatial-volume factor. The complete
coefficient square sum is formed before the bound. This improves
both constants of the inherited estimate based only on
\(\|S\|,\|S^{-1}\|\le16(m+7)\).

Congruence by the entire \((F_m^{\mathrm{can}})^{1/2}\)
retains the density in the exact ordered form

\[
\boxed{\begin{aligned}
&\sum_a
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x)\lambda^j(x)
\right]_a^\dagger
(F_m^{\mathrm{can}})^{-1}
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x)\lambda^j(x)
\right]_a\\
&\qquad=2\sum_{i,x,y,j,k}
h_i^j(x)(B_m^{-1})_{xj,yk}h_i^k(y)
F_m^{\mathrm{can}}.
\end{aligned}}
\tag{11}
\]

Thus the bound applies before choosing a fermionic state, including
the actual current-biased state, rather than only in the empty
state or a source-free trace.

## 4. The original coincident and cubic contacts

Equation (3) is not a map that preserves products at coincident
times. The full source theorem, equation (8), remains the exact
rule: first put all original \(\psi\) entries before all original
\(\bar\psi\) entries with their full Grassmann permutation sign,
and preserve the order within each list. After this operation the
normalized map is the corresponding ordered product of (4).

For example, retaining arbitrary full mode indices and their
spatial/color matrix entries, (7) gives exactly

\[
\begin{aligned}
\widehat{\bar\psi_s\psi_r}
&=\widehat{\bar\psi}_s\widehat\psi_r
 -(B_m^{-1})_{rs}I,\\
\widehat{\psi_r\bar\psi_s\psi_u}
&=\widehat\psi_r\widehat{\bar\psi}_s\widehat\psi_u
 -(B_m^{-1})_{us}\widehat\psi_r,\\
\widehat{\bar\psi_s\psi_r\psi_u}
&=\widehat{\bar\psi}_s\widehat\psi_r\widehat\psi_u
 -(B_m^{-1})_{rs}\widehat\psi_u
 +(B_m^{-1})_{us}\widehat\psi_r,\\
\widehat{\bar\psi_r\bar\psi_s\psi_u}
&=\widehat{\bar\psi}_r\widehat{\bar\psi}_s\widehat\psi_u
 +(B_m^{-1})_{ur}\widehat{\bar\psi}_s
 -(B_m^{-1})_{us}\widehat{\bar\psi}_r.
\end{aligned}
\tag{12}
\]

These include coincident indices. All other ordered quadratic and
cubic monomials follow from the same original rule; no source
contact is replaced by an independently chosen normal-ordering
prescription. The pairing cancellation in (7) does not remove a
cubic density derivative or an original Ward contact. If a mass
derivative is subsequently taken, it also differentiates this
contact matrix, with
\(\partial_mB_m^{-1}=-B_m^{-2}\), as well as the entire density
and both half-conjugations in (4).

The original Haar integration by parts puts the full electric mark
on the two ordered kernel derivatives. Its density derivative and
source derivative have combined into that exact identity, as in
[the complete normalization](inputs/actual_current_logarithmic_normalization.md),
equation (8). Applying (9) to the ensuing complete linear source
does not independently commute a kernel through the density.

## 5. Consequence for the actual two-boundary coefficients

The scalar calculation in
[the complete boundary envelope](../boundary/complete_boundary_kernel_envelope.md)
retains both boundary characters, both links of every endpoint
derivative, and both kernel legs. For its exact real coefficient
\(h_i^j(x;U,W,V)\) it proves

\[
\sum_{x,i,j}|h_i^j(x;U,W,V)|^2
<3888N^{-237}.
\tag{13}
\]

This is the entire coefficient of the signed original boundary
source, not a coefficient for only one orientation. Substituting
it into (9)--(10) proves for each complete triple of gauge fields

\[
\boxed{\begin{aligned}
\sum_a
\left(\widehat{
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x;U,W,V)\lambda^j(x)}_a
\right)^\dagger
\widehat{
\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x;U,W,V)\lambda^j(x)}_a
&\prec\frac{7776}{1+m}N^{-237}I\\
&\preceq\frac{20155392}{2591}N^{-237}I
\prec7780N^{-237}I.
\end{aligned}}
\tag{14}
\]

The exact rational arithmetic is
\(20155392/2591=7779+3/2591<7780\).
All original fermionic occupations and spinor outputs remain in
(14), with the full intervening density still present through
(3) and (11).

## 6. Actual-current consequence and the remaining thermal comparison

When the complete coefficient gives a gauge-invariant multiplication
source at the stated original current cut, (9) can be inserted into the actual
positive current norm. In the same presentation as
[the complete normalization](inputs/actual_current_logarithmic_normalization.md),
equation (16), this gives the exact identity

\[
\begin{aligned}
&\sum_{a,b}\left\|
\widehat{\sum_{x,i,j}\gamma_0\gamma_i h_i^j(x)\lambda^j(x)}_a
T^{(t-2)/2}T_{\chi_b}T^{(N-t-2)/2}
\right\|_2^2\\
&=2\sum_{i,b}\left\|
\left[\sum_{x,y,j,k}
h_i^j(x)(B_m^{-1})_{xj,yk}h_i^k(y)\right]^{1/2}
T^{(t-2)/2}T_{\chi_b}T^{(N-t-2)/2}
\right\|_2^2\\
&\le\frac{2}{1+m}
\left\|\sum_{x,i,j}|h_i^j(x)|^2\right\|_\infty
N^3Z_Nc_2(t).
\end{aligned}
\tag{15}
\]

All four original current outputs are summed over \(b\); the
original complete electric and magnetic current stays in
\(T_{\chi_b}\). The two propagation exponents sum to
\((N-4)/2\); their total in the squared Hilbert--Schmidt norm is
\(N-4\), with the complete two-step mark retained. No kinetic power is
substituted for either physical transfer arc. The numerator in
(15) is an inserted normalized-source norm; it is not the norm of
the physical boundary correction.

In that correction, \(h_i^j(x;U,W,V)\) depends on the two external
gauge arguments as well as the middle field. It therefore sits
inside the original integral kernel with the full density between
its two legs. The multiplication identity (15) cannot be used by
replacing this kernel with a source at a single cut. Such a move
would change its ordering and the surviving cross-gauge terms.
The exact integration of the middle field and the remaining full
thermal Gram are treated in
[the coherent sewing calculation](../sewing/complete_middle_integration_and_thermal_gram.md).
The remaining comparison with the actual \(N^3Z_Nc_2(t)\)
requires that ordered integrated estimate.

The local metric theorem and (14) do not supply numerator endpoint
signs, determinant exclusion on the possible-zero set, or the
original small-ratio sequence. The conditional pulse obstruction
does not rule out this remaining integrated comparison. The
original singular-chart Pfaffian polynomials, all source and cubic
contacts, both thermal arcs, independent physical histories, direct
Ward and the ledger remain unchanged. Reviewed score is
\(1011/25=40.44\), with zero new completion credit.

## Verification scope

The accompanying verifier has one primary exact algebra group.
It checks the full symbolic block inverse, the original coherent
four-spinor square in the complete canonical anticommutation
algebra with all cross-site metric entries, all quadratic and cubic
normal-order contacts, and the rational constants in (14). These
finite algebra checks are separate from the dimension-independent
proof above. They evaluate no physical interacting Haar integral,
current margin, numerator endpoint or determinant margin.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
