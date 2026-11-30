# Complete middle-slice integration and the ordered thermal boundary Gram

29 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Input PR #233, `b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b`,
tree `7938aede45f4573d44e70b93839ba2247a109e24`.
Original Wilson–Majorana B08.3, Issue 149, task `cliff40-15`.

The complete middle spatial gauge slice can be integrated before its
source Gram is bounded. The exact inequality below retains its full
fermion density and every cross product between two middle fields.
Its covariance remainder is a directly displayed nonnegative square.
The original single-slice source metric also has a uniform spatial
summability bound. Neither statement evaluates the remaining thermal
Gram at the actual integrated current.

The author supplied the exact diagonal-block observation for the
canonical conjugation matrix to `/root/current_margin_audit`, who
independently verified it and authored the complete source-metric
theorem. This paper uses that separately attributed theorem. The
coordinating author `/root` supplied the complete scalar boundary
estimate and agreed on expressing the middle integration through a
direct squared residual. No contribution here is offered as its own
independent review.

## 1. Original complete source and the fixed family

Keep

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The scalar coefficients \(h_i^j(x;U,W,V)\) used in the companion
[complete source metric](../normalization/exact_full_density_electric_car.md)
are here exactly the original two-boundary coefficients:

\[
\begin{aligned}
h_i^j(x;U,W,V)={}&
\frac{D_{i,W}^jK_J(U,W)
-\beta_N(D_{i,W}^j\sum_e x_e(U,W))K_J(U,W)}
{\beta_NK_J(U,W)}\\
&-\frac{D_{i,W}^jK_J(W,V)
-\beta_N(D_{i,W}^j\sum_e x_e(W,V))K_J(W,V)}
{\beta_NK_J(W,V)}.
\end{aligned}
\tag{2}
\]

All \(x\), all three directions \(i\), all three colors \(j\),
both links of \(D_i^j=L_{(x,i)}^j+R_{(x-e_i,i)}^j\), and both
boundary characters \(J,J+1\) are retained. The original spinor
source in every formula below is
\(\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}h_i^j(x;U,W,V)\lambda_b^j(x)\).
Index \(b\) is contracted; all four output positions \(a\) remain.
The complete coefficient bound from the
[boundary calculation](../boundary/complete_boundary_kernel_envelope.md)
is

\[
\sum_{x,i,j}h_i^j(x;U,W,V)^2<3888N^{-237}.
\tag{3}
\]

Every one of \(U,W,V\) is an entire original spatial link field.
Their use as kernel arguments does not identify the two independent
physical histories of the numerator or determinant. The fields in
(2) are not replacements for an original physical source.

## 2. Exact covariant spatial summability of the source metric

The inherited canonical hopping block is

\[
B_m=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),
\qquad (1+m)I\le B_m\le(m+7)I.
\tag{4}
\]

It is the identity on the two-spinor factor. The shifts in (4)
transport all three original adjoint colors, include every spatial
link, and have the original periodic boundary condition. They are
unitary; hence the exact operator-norm convergent expansion is

\[
B_m^{-1}
=\frac1{m+4}\sum_{r=0}^{\infty}
\left[\frac{\sum_i(T_i+T_i^\dagger)}{2(m+4)}\right]^r.
\tag{5}
\]

No term of this expansion is omitted. Each ordered length-\(r\)
path contributes its entire adjoint parallel transport, whose norm
is one. There are \(6^r\) paths starting at any site, with the
factor \(2^{-r}\) in (5). Define the distance between two sites
to be their shortest periodic lattice path length. For every
nonnegative integer \(R\), the complete color blocks therefore obey

\[
\boxed{
\sum_{y:\,\operatorname{dist}(x,y)\ge R}
\left\|(B_m^{-1})_{xy}\right\|
\le\frac1{1+m}\left(\frac3{m+4}\right)^R
\le\frac{2592}{2591}
\left(\frac{7776}{10367}\right)^R.}
\tag{6}
\]

For a path reaching such a \(y\), its length is at least \(R\).
Summing the nonnegative path-norm bound from \(r=R\) to infinity
gives (6). The same bound holds for column sums because the full
inverse is selfadjoint. It includes winding paths. Its constants
are independent of the original spatial volume and gauge field.

For clarity, the companion theorem's exact complete four-row square
is

\[
\begin{aligned}
&\sum_a\left(
(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}h_i^j(x;U,W,V)\lambda_b^j(x)
\right](F_m^{\mathrm{can}})^{-1/2}\right)^\dagger\\
&\hspace{8mm}\times\left(
(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}h_i^j(x;U,W,V)\lambda_b^j(x)
\right](F_m^{\mathrm{can}})^{-1/2}\right)\\
&=2\sum_i h_i^T B_m^{-1}h_i\,I
\le\frac2{1+m}\sum_{x,i,j}h_i^j(x;U,W,V)^2 I.
\end{aligned}
\tag{7}
\]

Here \(h_i\) is the companion theorem's complete real site-color
column for direction \(i\). Its quadratic form retains every
\(x,y,j,l\) cross term. Equation (6) proves its spatial
summability directly, without a hypothesis on interacting thermal
clustering. The uniform positivity of this one-slice block does not
assert a mass gap for the full four-dimensional Wilson matrix or
for the physical transfer.

## 3. Integrate the whole middle slice before taking its Gram

The exact original boundary source kernel is

\[
\begin{aligned}
&(v_JF_m^{\mathrm{can}})^{1/2}(U)
\int dW\,K_J(U,W)v_J(W)\\
&\quad\times F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
h_i^j(x;U,W,V)\lambda_b^j(x)\right](W)
K_J(W,V)(v_JF_m^{\mathrm{can}})^{1/2}(V).
\end{aligned}
\tag{8}
\]

This is precisely equation (12) of the
[inherited complete marked-current comparison](../../b08_bv_joint_remainder_20261129/current/complete_marked_current_comparison.md),
including its outer factors. The integral is over all \(3N^3\)
original middle spatial links. No source coefficient is removed.

At each fixed exterior pair \(U,V\), the middle matrix

\[
\int dW\,K_J(U,W)v_J(W)F_m^{\mathrm{can}}(W)K_J(W,V)
\tag{9}
\]

is strictly positive on the entire original Fock space. Indeed all
scalar weights are strictly positive, the complete canonical density
is strictly positive at every \(W\), and compactness at fixed
\(N,m\) gives a positive minimum. Its inverse below is therefore
well defined. It is not an inverse of a many-time Pfaffian or of
the noninjective finite-character transfer.

The following inequality performs the entire integration in (8)
before estimating the source square:

\[
\boxed{\begin{aligned}
&\sum_a\left\{
\int dW\,K_J(U,W)v_J(W)
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}h_i^j(x;U,W,V)\lambda_b^j(x)
\right](W)K_J(W,V)\right\}^\dagger\\
&\quad\times
\left[\int dW\,K_J(U,W)v_J(W)F_m^{\mathrm{can}}(W)K_J(W,V)\right]^{-1}\\
&\quad\times\left\{
\int dW\,K_J(U,W)v_J(W)
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}h_i^j(x;U,W,V)\lambda_b^j(x)
\right](W)K_J(W,V)\right\}\\
&\le 2\int dW\,K_J(U,W)v_J(W)K_J(W,V)
\left[\sum_i h_i(U,W,V)^T B_m(W)^{-1}h_i(U,W,V)\right]
F_m^{\mathrm{can}}(W)\\
&\le\frac{7776}{1+m}N^{-237}
\int dW\,K_J(U,W)v_J(W)F_m^{\mathrm{can}}(W)K_J(W,V).
\end{aligned}}
\tag{10}
\]

The source on the left remains coherently summed over the entire
space. The products of its two integrals retain all pairs of middle
fields and all signed site, color and direction terms. The first
bound in (10) is the more precise source-weighted result; it retains
the actual \(B_m(W)^{-1}\) quadratic form inside the integral.
The second uses (3) and (7). Its uniform numerical coefficient can
also be written exactly as \(20155392/2591\).

To prove the first inequality, expand the square of the following
full residual for each \(a,W\):

\[
\begin{aligned}
&(F_m^{\mathrm{can}}(W))^{-1/2}
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}h_i^j(x;U,W,V)\lambda_b^j(x)
\right](W)\\
&\quad-(F_m^{\mathrm{can}}(W))^{1/2}
\left[\int dW'\,K_J(U,W')v_J(W')F_m^{\mathrm{can}}(W')K_J(W',V)\right]^{-1}\\
&\qquad\times\left[\int dW'\,K_J(U,W')v_J(W')
F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
h_i^j(x;U,W',V)\lambda_b^j(x)\right](W')K_J(W',V)\right].
\end{aligned}
\tag{11}
\]

Multiply its adjoint times itself by the positive scalar
\(K_J(U,W)v_J(W)K_J(W,V)\), integrate all \(W\), and sum all
four outputs. The two cross terms are each minus the entire left
side of (10); the last square adds one copy of that same side.
The first square is exactly the first right side of (10), by (7).
Thus their difference is this nonnegative residual integral.
This proof retains the matrix order and uses no state-space
restriction. Equality would require the full residual (11) to
vanish almost everywhere; no such equality is assumed.

Congruence by the inverse square root of (9) bounds the normalized
integrated four-row square by
\(7776N^{-237}/(1+m)\). This is a consequence at each exterior
pair, with the complete unmarked middle density. It is not a
replacement of the physical normalization \(Z_Nc_2\).

## 4. Both ordered kinetic legs and their exact adjoints

All operators here remain in the same original potential-centered
presentation. Write the finite transfer in its inherited form
\(T^{\mathrm{char},J}=(v_JF_m^{\mathrm{can}})^{1/2}
K_J(v_JF_m^{\mathrm{can}})^{1/2}\).
No independent polar change of the finite and full sources is made.

In the next display, the derivative in the residual differentiates
the **first** kernel argument. Central convolution has
\(D_{i,U}^jK_J(U,W)=-D_{i,W}^jK_J(U,W)\), and the same
identity holds for its residual. Thus (8), as an integral operator,
is exactly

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
\tag{12}
\]

The two opposite kernel signs in (2) become the two same-sign
ordered terms in (12), because the left residual differentiated
the second argument. Both boundary characters remain in each
bracket. Multiplying the complete adjacent density factors in (12)
recovers exactly \(v_JF_m^{\mathrm{can}}[\lambda_b^j(x)]\),
including its different original annihilation and creation orders.

The first-argument residual is skew adjoint. The full pointwise
electric four-row source has adjoint matrix \(+C\gamma_0\).
Consequently the adjoint of the entire first ordered leg in (12)
is \(-C\gamma_0\) times the entire second leg. The sum therefore
has the original complete mark's adjoint matrix \(-C\gamma_0\).
Between full transfer powers, the squared norm of its first leg
equals that of its second leg with the two arc lengths interchanged.
They need not have equal norms at the fixed asymmetric cut \(t=N/3\).
Squaring the entire sum retains the two diagonal and both mixed
ordered products. No mixed leg or density contact is set to zero.

## 5. The exact remaining spatial-displacement thermal Gram

Use the complete operator kernel (8) between the unchanged original
powers \(T^{(t-2)/2}\) and \(T^{(N-t-2)/2}\), and sum all four
Hilbert–Schmidt norm squares. This is the boundary contribution to
the exact marked-column comparison; the other mark and propagation
differences in that comparison remain.

Translation invariance gives the following exact expansion. Take the
kernel (8) twice, with its full spatial sum in the first factor
evaluated at a site \(x\), and in the second at a site \(y\),
while keeping every \(i,j,b\) sum in each factor. Their contribution
to the full square is the ordered trace

\[
\begin{aligned}
\operatorname{Tr}_{\mathrm{physical}}\Bigg[
T^{N-t-2}
\Bigg\{(v_JF_m^{\mathrm{can}})^{1/2}
\int dW\,K_J(U,W)v_J(W)\\[-1mm]
\times F_m^{\mathrm{can}}\!\left[
\sum_{i,j}(\gamma_0\gamma_i)_{ab}
h_i^j(x;U,W,V)\lambda_b^j(x)\right](W)
K_J(W,V)(v_JF_m^{\mathrm{can}})^{1/2}\Bigg\}^{\dagger}
T^{t-2}\\
\times\Bigg\{(v_JF_m^{\mathrm{can}})^{1/2}
\int dW\,K_J(U,W)v_J(W)\\[-1mm]
\times F_m^{\mathrm{can}}\!\left[
\sum_{i,j}(\gamma_0\gamma_i)_{ab}
h_i^j(y;U,W,V)\lambda_b^j(y)\right](W)
K_J(W,V)(v_JF_m^{\mathrm{can}})^{1/2}\Bigg\}\Bigg].
\end{aligned}
\tag{13}
\]

The braces in (13) denote the integral operators with the displayed
kernels, not multiplication by their values at one exterior pair.
Operator composition integrates all their exterior arguments. The
two middle variables are independent integration variables in this
Gram, despite the identical dummy name used in the two braces.
The adjoint conjugates the entire first source and preserves the
original matrix order.

After summing \(a,x,y\), divide by the unchanged actual norm

\[
\sum_a\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\|_2^2
=N^3Z_Nc_2(t)>0.
\tag{14}
\]

For each displacement \(y-x\), every original spatial translate
of (13) has the same value. There are exactly \(N^3\) such
translates. Hence the normalized boundary square is exactly the
sum of (13) over all displacements, with \(x=0\), divided by
\(Z_Nc_2(t)\). This cancels one spatial volume factor, and retains
the complete displacement sum. The resulting scalar is real and
nonnegative as a whole; individual displacement and mixed-leg
terms may be signed or complex before their Hermitian pairing.

The full spatial covariance matrix is positive semidefinite because
it is the Gram of the complete propagated site columns. Its entries
therefore satisfy Hilbert-space Cauchy–Schwarz. Translation alone
bounds the absolute displacement sum by \(N^3\) times its
diagonal entry; it does not replace that sum by the diagonal entry.
No summable bound for these **thermal** cross terms at the divisor
\(Z_Nc_2(t)\) has been proved here.

The source metric summability (6) concerns a single middle density
with scalar coefficients at fixed exterior fields. Equation (13)
instead contains two complete middle source maps, the full
intervening thermal operators, and both gauge convolutions. The
matrix inequality (10) does not identify these different quadratic
forms. In particular, (9) is not a kernelwise expression for an
inverse of the full gauge convolution operator.

## 6. Contacts, scope and executed evidence

The original derivative current contains the complete
\(\{D_i^j,v_JF_m^{\mathrm{can}}[\lambda_b^j(x)]\}\).
Its density/source derivatives and induced cubic terms remain in
the inherited marked-current identity. Equations (2), (8), and
(12) rearrange only its required boundary correction. They neither
delete those contacts nor assert that the correction is the entire
Ward defect. Differentiation in mass or in original gauge links
still acts on every displayed density, source, kernel and outer
factor. A coincident polynomial source retains its exact coherent
map and is not replaced by a product of individually mapped fields.

Every original occupation, both thermal arcs, all singular-chart
Pfaffian coefficients and the independent physical histories remain.
No numerator endpoint, same-mass determinant margin, integrated
electric-origin exclusion or admissible small-ratio sequence follows
from (10). Ward, ledger, criteria and reviewed score
\(1011/25=40.44\) are unchanged.

The companion verifier has one primary method group. It checks
the exact noncommuting squared-residual identity using complete
finite matrices, its nonzero positive remainder, the spatial
geometric-series constants and original-period translation
multiplicities, and the original four-spinor leg-adjoint algebra.
Its matrix fixture is solely a check of the universal algebra in
(11); it is not a smaller physical fermion system or an evaluation
of the interacting gauge integral. The all-field and all-period
claims are the analytic arguments above. Exact source bytes and
the command receipt are recorded separately.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
