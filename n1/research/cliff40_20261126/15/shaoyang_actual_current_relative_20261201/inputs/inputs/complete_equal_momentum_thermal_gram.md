# The complete equal-momentum thermal Gram and a current witness in every sector

29 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Input PR #234, `241518db6c7078a89101b7c955c6997ca5dba7c6`,
tree `05b46f992853aaa063f029d7cc6b3f994bc1ae9e`.
Original Wilson–Majorana B08.3, Issue 149, task `cliff40-15`.

The spatially summed insertion has zero momentum transfer. Its exact
thermal Gram nevertheless contains every equal-momentum pair of
physical transfer states. For the original complete current, every one
of the spatial momentum sectors has a strictly positive contribution.
The latter assertion follows below from a degree-seven polynomial test
on the original gauge field, the complete current commutator, and the
full canonical source metric. It does not follow from Fourier
orthogonality alone.

The boundary/current comparison remains an exact weighted comparison
of these complete sectors. A uniform bound for that comparison is not
proved here. The single-slice spatial metric estimate is not used as a
thermal correlation bound.

## 1. Retained operators and the two ordered boundary legs

Keep the original family

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The inherited [full potential-centered transfer and complete mark](../../b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md)
are

\[
\begin{aligned}
T&=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2},\\
T_{\chi_a}&=(vF_m^{\mathrm{can}})^{1/2}KJ_aK(vF_m^{\mathrm{can}})^{1/2},\\
J_a&=vF_m^{\mathrm{can}}\!\left[\sum_x\chi^B(x)\right]_a
+\frac1{\beta_N}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\{D_i^j,vF_m^{\mathrm{can}}[\lambda_b^j(x)]\},\\
D_i^j&=L^j_{(x,i)}+R^j_{(x-e_i,i)}.
\end{aligned}
\tag{2}
\]

Here \(J_a\) is exactly the inherited middle differential expression,
not a new source. The braces include both compositions. Thus their
full density derivative, source derivative and induced cubic terms
remain. The magnetic term retains the complete spatial clover.
All four output values of \(a\) are kept; the original repeated
spinor index \(b\) is contracted.

Use exactly the full middle-integrated boundary kernel of the
[preceding sewing calculation](../../b08_bv_coherent_boundary_20261129/sewing/complete_middle_integration_and_thermal_gram.md),
equations (8) and (12). Written in its two ordered legs, it is

\[
\begin{aligned}
-\frac1{\beta_N}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\Big\{&
(v_JF_m^{\mathrm{can}})^{1/2}
[D_i^jK_J-\beta_N(D_i^j\sum_e x_e)K_J]
(v_JF_m^{\mathrm{can}})^{1/2}\\
&\quad\times(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\lambda_b^j(x)]
(F_m^{\mathrm{can}})^{-1/2}T^{\mathrm{char},J}\\
&+T^{\mathrm{char},J}(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\lambda_b^j(x)]
(F_m^{\mathrm{can}})^{-1/2}\\
&\quad\times(v_JF_m^{\mathrm{can}})^{1/2}
[D_i^jK_J-\beta_N(D_i^j\sum_e x_e)K_J]
(v_JF_m^{\mathrm{can}})^{1/2}\Big\}.
\end{aligned}
\tag{3}
\]

The derivative in each residual in (3) acts on its first kernel
argument. Each bracket retains both boundary characters \(J,J+1\)
and both endpoint links of \(D_i^j\). The complete spatial, direction
and color sums precede every estimate. In the formulas below,
“first ordered term of (3)” and “second ordered term of (3)” each
include the displayed factor \(-1/\beta_N\), the Clifford factor
and all their indicated sums. These descriptions label parts of the
existing operator; they do not define replacement physical sources.

The scalar and canonical factors adjacent to a source multiply to
exactly \(v_JF_m^{\mathrm{can}}[\lambda_b^j(x)]\). This keeps its
different original annihilation and creation orders. In particular,
the full intervening density is retained in both legs and in all
their products. The two middle integrations in a Gram are independent
integrations, as in the preceding equation (13).

## 2. Complete transfer/translation basis and all cross products

The spatial translation group is the full periodic lattice
\((\mathbb Z/N\mathbb Z)^3\). A spatial momentum label
\(\mathbf p\) runs through all its \(N^3\) characters; translation
by \(x\) multiplies that character by
\(\exp(2\pi i\mathbf p\cdot x/N)\).
The full positive transfer commutes with these translations. Its
strictly positive one-link convolution eigenvalues are
\(2e^{-\beta_N}I_{n+1}(\beta_N)/\beta_N\) for every integer
\(n\ge0\), where \(I_{n+1}\) is the modified Bessel function in
the inherited character expansion. The [complete canonical
transfer theorem](../../b08_bv_coherent_boundary_20261129/normalization/inputs/source_transfer_theorem.md)
retains the original physical space and all source orders. Its canonical
multiplication factor is invertible at fixed \(N,m\). Consequently
the original physical transfer is positive, injective and trace
class. Diagonalizing translations within each of its finite
dimensional eigenspaces gives a complete orthonormal basis with

\[
T|r,\mathbf p\rangle=\lambda_{r,\mathbf p}|r,\mathbf p\rangle,
\qquad \lambda_{r,\mathbf p}>0.
\tag{4}
\]

The label \(r\) enumerates every physical state in that momentum
sector, including all gauge and fermion content. The second state
label \(s\) below is independent. No energy, momentum, occupation,
gauge-history or spinor mode is removed.

For a site insertion at the origin, translating the entire original
operator gives the insertion at \(x\). Its spatial sum therefore has
the exact matrix element

\[
\begin{aligned}
&\left\langle r,\mathbf p\left|
\sum_x\text{the complete translated insertion at }x
\right|s,\mathbf q\right\rangle\\
&\quad=
\left(\sum_x e^{2\pi i(\mathbf p-\mathbf q)\cdot x/N}\right)
\left\langle r,\mathbf p\left|
\text{the complete insertion at }0
\right|s,\mathbf q\right\rangle\\
&\quad=N^3\,\mathbf1_{\{\mathbf p=\mathbf q\}}
\left\langle r,\mathbf p\left|
\text{the complete insertion at }0
\right|s,\mathbf q\right\rangle.
\end{aligned}
\tag{5}
\]

The last line is a finite character identity. It imposes equality
of the two momenta; it does not set their common value to zero.
Equation (5) applies separately to the two complete ordered legs in
(3), and to (2).

The full Gram of the actual current and both boundary legs is the
following positive semidefinite three-by-three matrix:

\[
\begin{aligned}
\sum_{\mathbf p}\sum_{r,s}
\lambda_{r,\mathbf p}^{t-2}\lambda_{s,\mathbf p}^{N-t-2}
\sum_a
\begin{pmatrix}
\overline{\langle r,\mathbf p|T_{\chi_a}|s,\mathbf p\rangle}\\
\overline{\langle r,\mathbf p|(\text{first ordered term of (3)})_a|s,\mathbf p\rangle}\\
\overline{\langle r,\mathbf p|(\text{second ordered term of (3)})_a|s,\mathbf p\rangle}
\end{pmatrix}
\begin{pmatrix}
\langle r,\mathbf p|T_{\chi_a}|s,\mathbf p\rangle&
\langle r,\mathbf p|(\text{first ordered term of (3)})_a|s,\mathbf p\rangle&
\langle r,\mathbf p|(\text{second ordered term of (3)})_a|s,\mathbf p\rangle
\end{pmatrix}.
\end{aligned}
\tag{6}
\]

Every entry is absolutely convergent by Hilbert–Schmidt
Cauchy–Schwarz for the full propagated columns. The bottom-right
two-by-two block contains both leg squares and both ordered mixed
leg products. Summing its four entries is the complete boundary
square. Summing the two off-diagonal entries in the first row is
the current–boundary mixed Gram; it is not assigned zero. In
particular, (6) does not inherit an unweighted Haar cancellation.

Equations (5)–(6) are also the complete evaluation of the spatial
displacement sum in the preceding sewing equation (13): each full
matrix element is \(N^3\) times its site-zero element with equal
momenta. Thus the full Gram has \(N^6\) multiplying that site-zero
state sum. Equivalently, the displacement formula has one factor
\(N^3\) from translating each pair and its entire displacement sum.
Both descriptions contain exactly the same cross terms.

The inherited adjoint is
\(T_{\chi_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi_b}\).
The adjoint of the first term of (3) is
\(-C\gamma_0\) times the second term, and conversely.
After exchanging \(r,s\) in (6), the current square and total
boundary square are each unchanged by \(t\mapsto N-t\).
The first-leg square at \(t\) is the second-leg square at
\(N-t\). The mixed current–first-leg entry at \(N-t\) is the
complex conjugate of the current–second-leg entry at \(t\).
These are identities in each retained momentum sector. They do not
identify the unequal arc lengths at the prescribed \(t=N/3\).

## 3. An explicit original gauge field and its full translation orbit

The following field is only an evaluation point for a test-vector
proof about the original operator. The original integration measure,
source, Hilbert space and every transfer state remain unchanged.

Choose the original unit spatial plaquette in directions 1 and 2
based at the origin, and use the inherited test function
\(f(U)=\operatorname{tr}_{\mathbf2}U_p/2\).
Set the two outgoing links at the origin to

\[
U_{(0,1)}=\frac{3I+4i\sigma_3}{5},\qquad
U_{(0,2)}=\frac{5I+12i\sigma_3}{13},
\tag{7}
\]

and set every other original spatial link to the identity.
The matrices are in \(SU(2)\), since \(3^2+4^2=5^2\) and
\(5^2+12^2=13^2\). Their oriented product at the selected plaquette
is \((63I-16i\sigma_3)/65\). The complete list of traces of the
spatial translates of this same plaquette is

\[
\frac12\operatorname{tr}_{\mathbf2}U_{p+x}
=\begin{cases}
63/65,&x=0,\\
3/5,&x=-e_2,\\
5/13,&x=-e_1,\\
1,&\text{all other }x.
\end{cases}
\tag{8}
\]

This enumerates all \(N^3\) translations for every admitted period.
Only the original plaquette contains both changed links. The two
remaining plaquettes in (8) contain exactly one of them; all other
plaquettes of this orientation contain neither. The periods in (1)
make these three locations distinct, including across a periodic
boundary.

Among all three spatial orientations, the seven nontrivial
plaquettes have traces \(63/65\) once, \(3/5\) three times and
\(5/13\) three times. Therefore the full spatial action and weight
at (7) are exactly

\[
\sum_{p\ \mathrm{spatial}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
=\frac2{65}+3\frac25+3\frac8{13}=\frac{40}{13},
\qquad v(U)=e^{-40\beta_N/13}=N^{-160/13}.
\tag{9}
\]

No plaquette contribution is omitted in (9).

## 4. The complete commutator and the explicit positive witness

Let \(\Omega\) be the original normalized canonical vacuum in the
complete \(2^{6N^3}\)-dimensional Fock space. It is gauge invariant
and fixed by spatial translations. It is a test vector, not a
replacement for the full physical space.

Use the following two gauge-invariant test vectors:

\[
(f-1)^2(f-3/5)^2(f-5/13)^2\Omega,
\qquad
f(f-1)^2(f-3/5)^2(f-5/13)^2\Omega.
\tag{10}
\]

They are polynomials of degrees six and seven in the original
plaquette trace. Each monomial contains at most six or seven
fundamental matrix coefficients on any of its four links. Its
highest character label is therefore at most six or seven,
respectively. A spatial sum of their
translates has the same maximum per-link label, because it is a sum
and does not multiply the translated polynomials.

At every nontrivial spatial translate of the field (7), both
polynomials in (10) and all their first link derivatives vanish.
This follows from the double roots at every value in (8) other than
\(63/65\). At the field (7), their common degree-six factor is

\[
\left(-\frac2{65}\right)^2
\left(\frac{24}{65}\right)^2
\left(\frac{38}{65}\right)^2
=\frac{1824^2}{65^6}>0.
\tag{11}
\]

The full expression \(J_a\) in (2) is first order in the original
link derivatives. The magnetic coefficient, the full density and
source derivatives, and all cubic contacts multiply the test vector
at that same gauge field. Consequently the entire \(J_a\)-images
of (10) also vanish at every other translated field. This uses the
double zeros on the full operator; it deletes no term of (2).

The [original complete-current anchor](../../b08_complete_current_20261128/anchor/complete_electric_commutator_anchor.md),
equations (3) and (15), supplies the scalar commutator and full
plaquette derivative sum used here. The commutator is exactly

\[
[J_a,f]=\frac2{\beta_N}vF_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}(D_i^jf)\lambda_b^j(x)
\right].
\tag{12}
\]

The complete magnetic term cancels inside this commutator, and both
electric ordered compositions supply the same derivative of \(f\).
It is the commutator of the full current, not a modified electric
current. The original plaquette derivative identity is
\(\sum_{x,i,j}(D_i^jf)^2=2(1-f^2)\): all four links occur in
two derivative slots, with all three colors retained.

The [complete canonical metric](../../b08_bv_coherent_boundary_20261129/normalization/exact_full_density_electric_car.md)
gives, on the entire original Fock space,

\[
\begin{aligned}
&\sum_a\left((F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}(D_i^jf)\lambda_b^j(x)
\right](F_m^{\mathrm{can}})^{-1/2}\right)^\dagger\\
&\qquad\times\left((F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}(D_i^jf)\lambda_b^j(x)
\right](F_m^{\mathrm{can}})^{-1/2}\right)\\
&=2\sum_i(D_i f)^TB_m^{-1}(D_i f)I
\ge\frac4{m+7}(1-f^2)I.
\end{aligned}
\tag{13}
\]

Here \(D_i f\) denotes the full site-color coefficient column in
the inherited metric, and \(B_m\le(m+7)I\) is its complete
covariant spatial hopping bound. Every site and color entry of
\(B_m^{-1}\) remains in the equality. No thermal correlation is
set to zero. The complete factorization in the same anchor,
equation (12), also gives

\[
F_m^{\mathrm{can}}
\ge e^{-18N^3}(2591/2592)^{6N^3}I.
\tag{14}
\]

To retain the density order explicitly, write each source before normalization
in (13) as \((F_m^{\mathrm{can}})^{1/2}\) times its displayed
normalized map times \((F_m^{\mathrm{can}})^{1/2}\).
In its squared norm the middle density is bounded using (14);
after summing (13), the remaining outer density is bounded using
(14) a second time. This proves

\[
\sum_a\left\|
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}(D_i^jf)\lambda_b^j(x)
\right]\Omega\right\|^2
\ge\frac{4e^{-36N^3}(2591/2592)^{12N^3}}{m+7}(1-f^2).
\tag{15}
\]

No eigenvector property of \(\Omega\) for the complete density is
assumed. Both noncommuting density factors were bounded as positive
operators on the full Fock space.

For each momentum \(\mathbf p\), form the complete sum of the
spatial translates of each test in (10), with coefficient
\(e^{-2\pi i\mathbf p\cdot x/N}\) at translation \(x\).
These are exact physical test vectors of that momentum. At the
field (7), every translated full \(J_a\)-image except the one at
\(x=0\) vanishes. Thus their values there are independent of
\(\mathbf p\) and equal to the untransformed \(J_a\)-images.
This finite character sum is only a construction of test vectors;
the complete physical basis and source stay intact.

Subtract \(63/65\) times the first resulting \(J_a\)-column from
the second. At (7), (11)–(12) give exactly \(1824^2/65^6\)
times \([J_a,f]\Omega\). Cauchy–Schwarz for these two complete
four-row columns, followed by (9) and (15), therefore proves the
following lower bound for the **sum of their two pointwise squares**,
in every momentum:

\[
\boxed{
\frac{2048\,1824^4}{4097\,65^{12}}
\frac{e^{-36N^3}(2591/2592)^{12N^3}N^{-320/13}}
{\beta_N^2(m+7)}
>0.}
\tag{16}
\]

Indeed the scalar factors are
\(16\beta_N^{-2}(m+7)^{-1}\), the two density factors in
(15), the square of (11), \(v(U)^2=N^{-320/13}\), and

\[
\frac{1-(63/65)^2}{1+(63/65)^2}=\frac{128}{4097},
\qquad16\cdot128=2048.
\tag{17}
\]

Equation (16) is a pointwise test-column bound. It is not a lower
bound for a thermal trace or a claim that the physical gauge
measure is supported on (7). Continuity makes at least one of the
two full \(J_a\)-columns nonzero as an element of the physical
Hilbert space, for every momentum and every mass in (1).

## 5. Passing the witness through the full transfer factors

Every character sum of the two tests (10) is a finite gauge
polynomial with maximum per-link label seven. The full \(K\) has
a strictly positive eigenvalue on every one of its finitely many
labels. Its coefficientwise inverse on these individual test
vectors is consequently a well-defined physical vector of the same
momentum. The inverse of \((vF_m^{\mathrm{can}})^{1/2}\) is
bounded at fixed \(N,m\), gauge covariant, and commutes with
spatial translations.

Apply \(T_{\chi_a}\) to the inverse complete outer density times
this coefficientwise \(K^{-1}\)-image. Formula (2) gives exactly
\((vF_m^{\mathrm{can}})^{1/2}K\) times the full \(J_a\)-image
of the original polynomial test. Full \(K\) is injective and the
outer density is invertible, so the nonzero four-row image proved
in (16) stays nonzero. Thus the original full current has a
nonzero block in every spatial momentum sector.

This inverse is only applied to the displayed finite test
polynomials for the full positive \(K\). No inverse of the
finite-character convolution, no Pfaffian division, no state-space
restriction, and no change of physical source is involved.

Since every weight in (4) is strictly positive, this proves, for
**every** momentum \(\mathbf p\),

\[
\boxed{
\sum_{r,s}\lambda_{r,\mathbf p}^{t-2}
\lambda_{s,\mathbf p}^{N-t-2}
\sum_a|\langle r,\mathbf p|T_{\chi_a}|s,\mathbf p\rangle|^2>0.}
\tag{18}
\]

Nonvanishing of a current block does not require two distinct
transfer eigenvalues in that block. Equation (18) therefore does
not assert a strict derivative Gram or a strict current Wronskian
separately in every momentum sector.

## 6. The precise actual-current comparison which remains

Summing all sectors in (18) gives the original normalization,

\[
\sum_{\mathbf p}\sum_{r,s}
\lambda_{r,\mathbf p}^{t-2}\lambda_{s,\mathbf p}^{N-t-2}
\sum_a|\langle r,\mathbf p|T_{\chi_a}|s,\mathbf p\rangle|^2
=N^3Z_Nc_2(t)>0.
\tag{19}
\]

The boundary square divided by (19) is therefore exactly the
weighted average, over all \(N^3\) momenta, of

\[
\frac{\displaystyle
\sum_{r,s}\lambda_{r,\mathbf p}^{t-2}\lambda_{s,\mathbf p}^{N-t-2}
\sum_a\left|
\langle r,\mathbf p|(\text{first ordered term of (3)})_a|s,\mathbf p\rangle
+\langle r,\mathbf p|(\text{second ordered term of (3)})_a|s,\mathbf p\rangle
\right|^2}
{\displaystyle
\sum_{r,s}\lambda_{r,\mathbf p}^{t-2}\lambda_{s,\mathbf p}^{N-t-2}
\sum_a|\langle r,\mathbf p|T_{\chi_a}|s,\mathbf p\rangle|^2}.
\tag{20}
\]

The weight of a momentum in this average is its strictly positive
denominator in (20) divided by (19). The weights sum to one.
In particular a uniform upper bound for (20) would be sufficient
for the same bound at actual \(c_2\). Positivity of each
denominator alone supplies no such uniform bound, and a bound for
only the \(\mathbf p=0\) state sector does not control this
average. The original current–boundary mixed entries are still
those of (6), with their full signs and both arc weights.

The actual source bound after the whole middle integration is the
preceding sewing equation (10). It is a matrix inequality at fixed
exterior fields with the full intervening density. Applying the
exact equal-momentum representation above retains all remaining
gauge convolutions and thermal propagation; it does not identify
that middle matrix inverse with an inverse of the thermal operator.
The complete thermal comparison (20), including electric–magnetic
interference in its denominator, remains to be bounded.

No actual signed numerator endpoint, determinant margin on the
possible-zero set, electric-origin exclusion, or admissible
small-ratio sequence is obtained here. The full singular-chart
Pfaffian polynomials, both arcs and independent physical histories
are preserved by the inherited exact transfer/source identities.
Ward, ledger, acceptance criteria and score \(1011/25=40.44\)
are unchanged.

## 7. Executed evidence and scope

The companion verifier has one primary method group. It enumerates
the complete original spatial plaquette field at periods 36 and 39,
checks every translated trace in (8) and all spatial plaquettes in
(9), expands both exact test polynomials, checks every required
double zero and the rational coefficient in (16), and verifies the
complete finite-character sums and ordered four-spinor arc
identities by exact arithmetic. No numerical transfer spectrum or
interacting thermal integral is substituted for (18)–(20).

The all-period positivity theorem is the full-source argument in
sections 3–5, with the pinned original canonical metric and density
bounds. The finite replay checks its concrete geometry and algebra.
It does not by itself prove a mass-uniform or cutoff-uniform
thermal error estimate. Exact input blobs, command and output are
recorded in the companion provenance and receipt.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
