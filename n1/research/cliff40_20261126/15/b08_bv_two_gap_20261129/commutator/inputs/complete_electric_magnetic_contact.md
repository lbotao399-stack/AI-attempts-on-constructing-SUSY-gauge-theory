# The complete electric–magnetic contact and its thermal placement

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Input PR #236, `f029481e684c69c9d0a0d69da4dccae9fedb08a9`,
tree `b67e0620e3d8ee4b0f5e31a34314987b7a4732df`.
Original Wilson–Majorana B08.3, Issue 149, task `cliff40-15`.

The complete symmetrized electric–magnetic middle product has no
derivative on a subsequent gauge wavefunction. Its exact remainder
is a quadratic fermion contact containing the derivative of the
entire left-divided magnetic source. It is bounded by
\(27000N^3/\beta_N\) on the original mass window. The complete
spatial sum of this contact does not vanish: an exact calculation at
the original flat field gives a nonzero pairing polynomial.

Its traced contribution after full transfer sewing is independent of
the separation. Its centered derivative therefore cancels exactly.
The desired electric derivative row remains in the displayed full
thermal commutators. This local bound does not establish a positive
lower margin for \(A+C\), and no sign of \(C\) is inferred.

## 1. Original operators, full density and source ordering

Keep

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]

Use the original hat for the normalized canonical source map,
\(\widehat{\mathcal O}=(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\mathcal O](F_m^{\mathrm{can}})^{-1/2}\).
The complete current sources and their original endpoint derivative
are

\[
\begin{aligned}
\chi^E&=\sum_{i,j}\gamma_0\gamma_i F_{0i}^{,j}\lambda^j,
&\chi^B&=\sum_{k<l,j}\gamma_k\gamma_l F_{kl}^{,j}\lambda^j,\\
D_i^j&=L^j_{(x,i)}+R^j_{(x-e_i,i)},
&T&=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{2}
\]

The [original condition](../../b08_bv_momentum_gram_20261129/signed/inputs/original_condition.md)
fixes both current terms in (2). The clover is the complete four-leaf
expression in [the original current theorem](../../b08_bv_momentum_gram_20261129/signed/inputs/current_and_ward.md),
equation (4). The original temporal-diagonal coherent frame and complete Majorana
column are retained. The original canonical orders are

\[
F_m^{\mathrm{can}}[\psi]=cF_m^{\mathrm{can}},\qquad
F_m^{\mathrm{can}}[\bar\psi]=F_m^{\mathrm{can}}c^\dagger,
\quad
\lambda=(\epsilon\bar\psi^T,\psi)^T,
\quad \epsilon_{12}=1.
\tag{3}
\]

All \(6N^3\) canonical modes and all Fock occupations remain.
The complete normalized electric middle expression is

\[
\frac1{\beta_N}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
(F_m^{\mathrm{can}})^{-1/2}
\{D_i^j,F_m^{\mathrm{can}}[\lambda_b^j(x)]\}
(F_m^{\mathrm{can}})^{-1/2}.
\tag{4}
\]

Both ordered compositions, both endpoint links, the derivative of
the full density and source, and their cubic contacts occur in (4).
The [complete marked-source normalization](../../b08_bv_momentum_gram_20261129/comparison/complete_endpoint_principal_comparison.md),
equations (17)–(18), retains precisely these products. The actual
complete marked operators are exactly

\[
T_{\chi^E_a}=T\,[\text{the complete expression (4)}]_a\,T,
\qquad
T_{\chi^B_a}=T\,\widehat{\sum_x\chi^B(x)}_a\,T.
\tag{5}
\]

The scalar spatial Wilson weight cancels in the normalized
anticommutator (4) by its full product rule; it remains in both
outer transfers in (5). The inverse density in this note is the
strictly positive one-slice canonical matrix. No background
Pfaffian or many-time Wilson matrix is divided out.

## 2. Exact cancellation of the external derivative

The [complete canonical metric](../../b08_bv_coherent_boundary_20261129/normalization/exact_full_density_electric_car.md),
equations (4)–(7), gives the full normalized annihilation and creation
identities

\[
\{\widehat\psi_r,\widehat\psi_s\}=0,
\qquad
\{\widehat{\bar\psi}_r,\widehat{\bar\psi}_s\}=0,
\qquad
\{\widehat\psi_r,\widehat{\bar\psi}_s\}
=(B_m^{-1})_{rs}I.
\tag{6}
\]

The labels in (6) include every site, color and coherent spinor
position. The first two equalities are exact conjugates of the
original same-order anticommutators; no spatial entry is omitted.

In the original frame, \(\gamma_0\gamma_i\) swaps the two
coherent output blocks, whereas \(\gamma_k\gamma_l\) preserves
them. The pointwise electric row has adjoint \(+C\gamma_0\),
and the magnetic row has adjoint \(-C\gamma_0\).
The matrix \(C\gamma_0\) is real symmetric in this frame.
The complete same-order identities in (6) therefore give

\[
\boxed{
\sum_a
\left(\widehat{\gamma_0\gamma_i\lambda^j(x)}_a\right)^\dagger
\widehat{\sum_y\chi^B(y)}_a
=
\sum_a
\left(\widehat{\sum_y\chi^B(y)}_a\right)^\dagger
\widehat{\gamma_0\gamma_i\lambda^j(x)}_a .}
\tag{7}
\]

To check the sign, subtract the right side from the left and use
the two pointwise adjoint formulas. The result contracts
\(C\gamma_0\) with anticommutators of the two rows.
Its off-diagonal coherent blocks pair two annihilation rows or
two creation rows. Each is zero by (6). Thus (7) is equality
of two complete quadratic operators, not a vanishing mixed
physical center.

The full normalized electric anticommutator, at each fixed
\(x,i,j\), has the exact ordered expansion

\[
\begin{aligned}
&(F_m^{\mathrm{can}})^{-1/2}
\{D_i^j,F_m^{\mathrm{can}}[\gamma_0\gamma_i\lambda^j(x)]_a\}
(F_m^{\mathrm{can}})^{-1/2}\\
={}&\{D_i^j,\widehat{\gamma_0\gamma_i\lambda^j(x)}_a\}\\
&+(F_m^{\mathrm{can}})^{-1/2}
\big(D_i^j(F_m^{\mathrm{can}})^{1/2}\big)
\widehat{\gamma_0\gamma_i\lambda^j(x)}_a\\
&-\widehat{\gamma_0\gamma_i\lambda^j(x)}_a
\big(D_i^j(F_m^{\mathrm{can}})^{1/2}\big)
(F_m^{\mathrm{can}})^{-1/2}.
\end{aligned}
\tag{8}
\]

Derivatives in parentheses differentiate only their entire
coefficient matrix. Equation (8) retains the original density
commutators rather than commuting the density through a source.

## 3. The complete quadratic contact

On smooth full-Fock gauge sections, the following identity is exact:

\[
\boxed{\begin{aligned}
&\sum_a\Big\{
[\text{the complete expression (4)}]_a^\dagger
\widehat{\sum_y\chi^B(y)}_a
+\left(\widehat{\sum_y\chi^B(y)}_a\right)^\dagger
[\text{the complete expression (4)}]_a\Big\}\\
={}&-\frac1{\beta_N}\sum_{x,i,j,a}\Bigg\{
\left(\widehat{\gamma_0\gamma_i\lambda^j(x)}_a\right)^\dagger
(F_m^{\mathrm{can}})^{1/2}\\
&\qquad\times D_i^j\left((F_m^{\mathrm{can}})^{-1}
 F_m^{\mathrm{can}}\!\left[\sum_y\chi^B(y)\right]_a\right)
(F_m^{\mathrm{can}})^{-1/2}
+\text{the adjoint of this entire ordered product}\Bigg\}.
\end{aligned}}
\tag{9}
\]

The derivative on the right differentiates the complete displayed
magnetic coefficient matrix only. There is no derivative on a
subsequent wavefunction. The right side is a bounded multiplication
operator on the original gauge/Fock space at each admitted cutoff.

For an explicit product-rule verification, first replace (4) by
(8). In the two terms containing \(\{D_i^j,
\widehat{\gamma_0\gamma_i\lambda^j(x)}\}\), the coefficient of
the subsequent derivative is twice the difference in (7), hence
zero. Differentiating (7) leaves minus the electric-row adjoint
times the derivative of the magnetic row, and its adjoint.
The last two terms of (8) add exactly the commutator with
\(\big(D_i^j(F_m^{\mathrm{can}})^{1/2}\big)
(F_m^{\mathrm{can}})^{-1/2}\). Their full sum inside that product
is

\[
\begin{aligned}
&D_i^j\widehat{\sum_y\chi^B(y)}_a
-\left[
\big(D_i^j(F_m^{\mathrm{can}})^{1/2}\big)
(F_m^{\mathrm{can}})^{-1/2},
\widehat{\sum_y\chi^B(y)}_a\right]\\
&\qquad=(F_m^{\mathrm{can}})^{1/2}
D_i^j\left((F_m^{\mathrm{can}})^{-1}
 F_m^{\mathrm{can}}\!\left[\sum_y\chi^B(y)\right]_a\right)
(F_m^{\mathrm{can}})^{-1/2}.
\end{aligned}
\tag{10}
\]

This proves every term and its order in (9).

The complete left-divided coherent dictionary is

\[
\begin{aligned}
(F_m^{\mathrm{can}})^{-1}F_m^{\mathrm{can}}[\bar\psi]
&=c^\dagger,\\
(F_m^{\mathrm{can}})^{-1}F_m^{\mathrm{can}}[\psi]
&=B_m^{-1}c-B_m^{-1}A_{\mathrm{can}}^\dagger(c^\dagger)^T.
\end{aligned}
\tag{11}
\]

It follows by multiplying the exact full canonical conjugation
matrix. Consequently the derivative in (9) differentiates every
original magnetic clover coefficient and the following complete
annihilation-order coefficients:

\[
\begin{aligned}
D_i^jB_m^{-1}
&=-B_m^{-1}(D_i^jB_m)B_m^{-1},\\
D_i^j(-B_m^{-1}A_{\mathrm{can}}^\dagger)
&=B_m^{-1}(D_i^jB_m)B_m^{-1}A_{\mathrm{can}}^\dagger
-B_m^{-1}(D_i^jA_{\mathrm{can}}^\dagger).
\end{aligned}
\tag{12}
\]

The creation order in (11) retains the derivative of its entire
curvature coefficient. Thus every term in (10) is still a linear
canonical fermion, with complete density, pairing and curvature
derivatives. Its product with the electric linear row in (9) is
quadratic. The original cubic terms in (4) have been included in
this exact contraction, not dropped.

These are products of specified canonical operators. No
coincident Grassmann source is replaced by a product of individually
mapped fields; the original joint source map and its contacts remain.

## 4. A uniform extensive bound, retaining the full clover and inverse

The inherited spatial matrices satisfy

\[
B_m=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),
\quad
A_{\mathrm{can}}=\frac i2\sum_{i=1}^3
(\epsilon\sigma_i)(T_i-T_i^\dagger),
\quad
\|A_{\mathrm{can}}\|\le3.
\tag{13}
\]

Their complete inverse blocks obey the
[original row and column sum theorem](../../b08_bv_coherent_boundary_20261129/sewing/complete_middle_integration_and_thermal_gram.md),
equations (4)–(6): the
bound
\(\sum_y\|(B_m^{-1})_{xy}\|\le(1+m)^{-1}\), with every
winding path included. For a fixed original endpoint derivative,
\(D_i^jB_m\) and \(D_i^jA_{\mathrm{can}}\) have both rows and
columns supported on the three sites \(x-e_i,x,x+e_i\), and

\[
\|D_i^jB_m\|\le1,\qquad
\|D_i^jA_{\mathrm{can}}\|\le1.
\tag{14}
\]

Each of the two differentiated links contributes an off-diagonal
pair of blocks with norm at most \(1/2\). The adjoint generator
has norm one, and all complete transports and Clifford factors
have norm one. The triangle inequality gives (14).

For each site the three original magnetic curvature color vectors
have total squared norm at most twelve. Indeed each four-leaf
clover color vector has norm at most two. The full two-row bare
magnetic coefficient block at a site therefore has operator norm
at most \(\sqrt{12}\), by the complete Pauli trace. Its product
with \(B_m^{-1}\), restricted to any three specified sites, has
Frobenius norm at most \(6\sqrt2/(1+m)\). This follows by the
full inverse column-sum bound and by keeping all six coherent
color-spinor columns at each of those three sites.

Each original spatial link occurs in sixteen based clover leaves,
eight in each of its two planes. Differentiating one leaf contributes
at most \(1/4\) to the curvature color norm. The two endpoint
links therefore give

\[
\sum_{y,\,k<l}\|D_i^j F_{kl}(y)\|_{\mathrm{color}}\le8.
\tag{15}
\]

All leaf orientations and the derivative of every inverse link
are included. The derivative of the full two-row magnetic
coefficient matrix consequently has Frobenius norm at most
\(8\sqrt2\).

Apply (11)–(15), retaining both coherent orders. Before the final
half-conjugation in (10), the total coefficient-row Frobenius norm
of its four linear fermions is at most

\[
\begin{aligned}
&8\sqrt2
+\frac{8\sqrt2}{1+m}+\frac{6\sqrt2}{(1+m)^2}
+\frac{24\sqrt2}{1+m}+\frac{18\sqrt2}{(1+m)^2}
+\frac{6\sqrt2}{1+m}\\
&\qquad=\sqrt2\left[8+\frac{38}{1+m}+\frac{24}{(1+m)^2}\right]<100.
\end{aligned}
\tag{16}
\]

The first term is the creation-order curvature derivative. The
next two are the annihilation coefficient derivatives. The last
three retain the entire pairing coefficient and its derivative.
The last strict inequality follows from the exact rational check

\[
2\left[8+38\frac{2592}{2591}
+24\left(\frac{2592}{2591}\right)^2\right]^2<10000.
\tag{17}
\]

The [corrected complete-current anchor](../../b08_complete_current_20261128/anchor/complete_electric_commutator_anchor.md),
equation (9), proves \(\|S\|,\|S^{-1}\|\le16(m+7)\) on all
linear canonical fermions. The full half-conjugation therefore has
norm at most \(4\sqrt{m+7}\), with the original canonical source
normalization. Hence the squared norm of the four-row column in (10) is
at most \(160000(m+7)I\). The exact electric metric gives
\(\sum_a(\widehat{\gamma_0\gamma_i\lambda^j(x)}_a)^\dagger
\widehat{\gamma_0\gamma_i\lambda^j(x)}_a\le2I/(1+m)\).
Operator Cauchy–Schwarz on these full columns bounds each summand
of (9), including its adjoint, by

\[
800\sqrt{\frac{2(m+7)}{1+m}}<3000,
\qquad
1280000\frac{18143}{2591}<9000000.
\tag{18}
\]

There are \(9N^3\) complete endpoint/direction/color terms.
The operator norm of the entire right side of (9) is therefore

\[
\boxed{\left\|\text{the complete operator in (9)}\right\|
<\frac{27000N^3}{\beta_N}.}
\tag{19}
\]

This bound is uniform in all original spatial gauge fields and
the mass cap. It is a bound for the complete ordered operator,
with all signed cross terms retained before the norm estimate.

## 5. The complete spatial contact does not cancel

At the original flat field, all \(U_e=I\) and every magnetic
clover coefficient is zero. The density and pairing are still the
complete original matrices. In (12), all terms multiplying a
magnetic curvature coefficient vanish at this field; its full
curvature derivative remains.

For a link variation in the original generator convention,
the derivative of one based leaf in
\((U_p-U_p^{-1})/8\) is its oriented incidence times \(T_j/4\).
Keeping all four leaves and both endpoint links gives the exact
Fourier identity

\[
\begin{aligned}
&\sum_y e^{ip\cdot y}
 D_{i,y}^{,j}F_{kl}^{,a}(x)\big|_{U=I}\\
&\quad=i\delta_{aj}e^{ip\cdot x}
\left[
\delta_{il}(1+\cos p_l)\sin p_k
-\delta_{ik}(1+\cos p_k)\sin p_l
\right].
\end{aligned}
\tag{20}
\]

Here \(p\) ranges over the entire original periodic spatial
momentum lattice. This is a complete finite Fourier transform of
the original clover derivative, not a selection of physical modes.

For clarity, write the original canonical creation rows in that
complete Fourier basis as
\(c^{j\dagger}(p)=N^{-3/2}\sum_x e^{ip\cdot x}c_x^{j\dagger}\).
Contracting all four original output spinors in (9) gives at the
flat field exactly

\[
\begin{aligned}
-\frac2{\beta_N}\Bigg\{&(F_m^{\mathrm{can}})^{1/2}
\sum_{p,j,\ell}
\sin p_\ell\left(2+\sum_{k\ne\ell}\cos p_k\right)\\
&\quad\times c^{j\dagger}(p)\sigma_\ell\epsilon
\big(c^{j\dagger}(-p)\big)^T
(F_m^{\mathrm{can}})^{-1/2}
+\text{the adjoint of this entire ordered operator}\Bigg\}.
\end{aligned}
\tag{21}
\]

The full sum in (21) retains all momenta and all three colors.
Each \(\sigma_\ell\epsilon\) is symmetric in its complete
two-spinor entries. Its coefficient is odd under \(p\mapsto-p\),
so the two ordered creation terms add after their fermionic signs
are retained.

The original periods admit \(p=(2\pi/3,0,0)\). Its coefficient
inside the sum is \(2\sqrt3\,\sigma_1\epsilon\ne0\).
The term with \(-p\) adds the same normal-ordered coefficient.
The creation polynomial in (21) is therefore nonzero. It raises
fermion number by two and is nilpotent on the complete finite Fock
space. Similarity by the positive full density preserves both
properties relevant here: nonzero and nilpotent. A nonzero
nilpotent operator cannot be skew adjoint. Thus its sum with its
adjoint in (21) is nonzero, for every admitted mass.

This rules out cancellation of the complete spatial contact as an
operator identity. At this same flat field every curvature and its
spatial covariant divergence vanish. The surviving term is the
explicit fermion pairing contact (21); it cannot be replaced by a
vanishing magnetic Bianchi multiplication term. Away from the flat
field, all curvature, inverse-spatial-matrix and pairing derivatives
in (12) remain. No integrated physical center is evaluated at this
single field.

## 6. Exact thermal sewing and centered cancellation of the contact

Insert (5) into the original two-source thermal trace and use only
the complete adjacent transfer factors. The real mixed trace is
one half of

\[
\begin{aligned}
\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\mathrm{physical}}\Big[
T^{N-t}&[\text{the complete expression (4)}]_a^\dagger
T^t\widehat{\sum_x\chi^B(x)}_a\\
+T^{N-t}&\left(\widehat{\sum_x\chi^B(x)}_a\right)^\dagger
T^t[\text{the complete expression (4)}]_a\Big].
\end{aligned}
\tag{22}
\]

Move only the displayed interior \(T^t\) to the right in each
summand, with its full commutator retained. Equation (22) becomes

\[
\begin{aligned}
&\frac1{N^3Z_N}
\operatorname{Tr}_{\mathrm{physical}}
\left[T^N\,\text{the complete operator in (9)}\right]\\
&+\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\mathrm{physical}}\Bigg[
T^{N-t}[\text{the complete expression (4)}]_a^\dagger
\left[T^t,\widehat{\sum_x\chi^B(x)}_a\right]\\
&\hspace{37mm}+T^{N-t}
\left(\widehat{\sum_x\chi^B(x)}_a\right)^\dagger
\left[T^t,[\text{the complete expression (4)}]_a\right]
\Bigg].
\end{aligned}
\tag{23}
\]

Expression (23), like (22), is twice the real mixed pairing. The
factor \(1/2\) stated before (22) applies to its entire right
side, including both transfer commutators.

All derivatives and commutators first act on the original smooth
gauge/Fock domain. The full transfer powers at the prescribed
separations supply the inherited smoothing and trace-class
extensions; (19) controls the coincident multiplication term.
Both neighboring original thermal traces are finite. The identity
therefore passes to their complete physical traces.

The first line of (23) is independent of \(t\). Since the
partition in the centered derivative is fixed, it contributes
exactly zero to
\(-\partial_0^c\operatorname{Re}\langle\chi^E,\chi^B\rangle_t\).
The two full commutator terms in (23) remain. No norm bound for
the local contact in (19), and no hypothetical sign for it,
signs this derivative row.

The requested weaker row is
\(A+C=-\partial_0^c\operatorname{Re}\langle\chi^E,\chi\rangle_t\),
with \(G_{\mathrm{plus}}=-\partial_0^cc_2>0\).
On \(P=0\), the original determinant relation is
\(\delta/W=(A+C)/G_{\mathrm{plus}}\).
Equations (9), (19) and (23) do not establish a positive lower
bound for that ratio. They identify an exact local contact and
why its complete thermal contribution cannot replace the needed
signed commutator estimate. They do not impose \(C>0\) as a
requirement.

The complete transfer, both electric boundary legs when a finite
character comparison is made, all magnetic terms, both arcs,
every equal-momentum state sector and the independent physical
histories remain. The original Pfaffian polynomials and singular
charts, Ward, ledger and acceptance criteria are unchanged.
No endpoint or determinant margin is certified; the reviewed
score remains \(1011/25=40.44\).

## 7. Exact verification and source pins

The companion verifier checks one primary method group: the full
canonical ordering and contact identity, all original clover
incidences and their Fourier symbol, and the exact rational bounds
used above. Finite canonical matrices or coefficient algebras
check the universal identities only; they are not a smaller
physical model or an interacting integral. The all-field and
all-period claims are the analytic calculations above. Exact
original input blobs and the command receipt are recorded in the
companion provenance and receipt.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
