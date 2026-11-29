# A complete marked-transfer comparison for the same physical current

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/current_margin_audit`. Input: PR #230,
`24f76c47a2763848e40f95aaaa58f7ffc485c0eb`.

This is an independent attempt to normalize the source-weighted remainder
by the actual physical current. It derives the complete character-marked
current, including its electric boundary correction, and an exact
three-trace comparison in the original physical Hilbert space. The needed
mixed trace is not evaluated. No positive relative current margin,
numerator endpoint, or determinant exclusion is claimed.

The complete Pfaffian polynomial, original canonical field, all four
spinor outputs, both thermal arcs, and the two independent physical
histories remain unchanged. No source or state sector is discarded.

## 1. The finite character center has a positive transfer representation

Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta_N=4\log N,
\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

Use the original finite plaquette kernel of the
[character theorem](inputs/finite_character_coefficients.md):

\[
k_J(x)=\sum_{n=0}^{J}
\frac{2(n+1)e^{-\beta_N}I_{n+1}(\beta_N)}{\beta_N}
\operatorname{tr}_{n/2}(U),\qquad x=\tfrac12\operatorname{tr}_{\mathbf2}U.
\tag{2}
\]

All coefficients in (2) are positive. The same full gauge-domain
estimate established in the
[positive finite-weight proof](inputs/finite_character_positive_weight.md),
equations (16a)--(16b), is

\[
\left|\frac{k_J(x)}{e^{-\beta_N(1-x)}}-1\right|
\le N^8q_{N,J}<N^{-120}<1.
\tag{3}
\]

In particular the finite kernel is strictly positive at every original
plaquette value. This is a statement about the gauge kernel, not the
pointwise sign of a Pfaffian-source polynomial.

The original transfer notation `K`, `v`, `F_m^{can}` and `T` is fixed by
the [complete canonical transfer](inputs/complete_current_transfer.md),
equations (1)--(5). Append `J` to the scalar gauge factors only:

\[
\begin{aligned}
K_J(U,W)&=\prod_{e\ \mathrm{spatial}}
k_J\!\left(\tfrac12\operatorname{tr}_{\mathbf2}(U_e^{-1}W_e)\right),\\
v_J(U)&=\prod_{p\ \mathrm{spatial}}
k_J\!\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right),\\
T^{\mathrm{char},J}
&=(v_JF_m^{\mathrm{can}})^{1/2}K_J(v_JF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{4}
\]

There are `3N^3` factors in each of the first two products. The complete
fermion operator `F_m^{can}` is unchanged; its original finite-volume
strict positivity on the full occupation space holds throughout (1).

Each single-link convolution in `K_J` has eigenvalue

\[
\frac{2e^{-\beta_N}I_{n+1}(\beta_N)}{\beta_N}
\quad(0\le n\le J),\qquad 0\quad(n>J).
\tag{5}
\]

Thus `K_J`, and therefore `T^{char,J}`, is positive semidefinite on the
same full physical Hilbert space as `T`. It need not be injective.
The exact spatial density and all finite-volume canonical factors in
(4) remain present.

The original full two-step source kernel gives its finite counterpart
directly, without a derivative shortcut:

\[
\begin{aligned}
T_{\chi_a}^{\mathrm{char},J}(U_-,U_+)
={}&(v_JF_m^{\mathrm{can}})^{1/2}(U_-)
\int dU_0\,K_J(U_-,U_0)v_J(U_0)\\
&\quad\times F_m^{\mathrm{can}}
 \!\left[\sum_x\chi_a(U_-,U_0,U_+;x)\right](U_0)
 K_J(U_0,U_+)\,
 (v_JF_m^{\mathrm{can}})^{1/2}(U_+).
\end{aligned}
\tag{6}
\]

Every original backward and forward clover leaf lies inside (6).
The canonical Majorana source map is exactly that of the input; no
retained Pfaffian is divided out. The kernel is bounded and
Hilbert--Schmidt: all original gauge spaces are compact, the full
fermionic occupation space is finite at fixed volume, and all displayed
densities and source kernels are bounded there.

Taking its adjoint exchanges the two steps, reverses the clover paths,
and applies the complete original coherent-source adjoint identity.
The kernels `K_J` are real symmetric, and the outer factors in (6)
are selfadjoint. The proof of equations (8)--(9) of the
[original complete-current dictionary](inputs/complete_current_coherent_adjoint.md)
therefore applies unchanged and gives

\[
\big(T_{\chi_a}^{\mathrm{char},J}\big)^\dagger
=(-C\gamma_0)_{ab}T_{\chi_b}^{\mathrm{char},J},
\qquad (-C\gamma_0)^\dagger(-C\gamma_0)=I_4.
\tag{7}
\]

The four components close under adjoint; they are not asserted to be
individually selfadjoint. Translation invariance and the same thermal
trace dictionary consequently give

\[
\boxed{
N^3\widehat c_2^{\mathrm{char},J}(t)
=\sum_a\left\|
(T^{\mathrm{char},J})^{(t-2)/2}
T_{\chi_a}^{\mathrm{char},J}
(T^{\mathrm{char},J})^{(N-t-2)/2}
\right\|_2^2\ge0.}
\tag{8}
\]

The center in (8) is exactly the original complete Berezin polynomial
integrated against the finite character gauge weight. Its source has not
changed. All traces and Hilbert--Schmidt norms are on the original full
physical space. Equation (8) proves nonnegativity, not strict positivity
or a numerical margin at an original mass.

## 2. The electric marked kernel has an essential boundary correction

The original derivative mark, equation (1) of the complete transfer
input, uses `Xk=beta_N (Xx)k`. For the finite kernel the exact identity is

\[
\begin{aligned}
Xk_J-\beta_N(Xx)k_J
=-e^{-\beta_N}(Xx)\bigg[
I_{J+1}(\beta_N)\frac{d}{dx}\operatorname{tr}_{(J+1)/2}(U)
 +I_{J+2}(\beta_N)\frac{d}{dx}\operatorname{tr}_{J/2}(U)
\bigg].
\end{aligned}
\tag{9}
\]

Both boundary characters are required. For the original endpoint
derivative `D_i^j` and a product kernel `K_J(U,W)`, define no new
force source: its complete discrepancy is the explicit expression

\[
\begin{aligned}
&D_{i,W}^jK_J(U,W)
-\beta_N\left(D_{i,W}^j\sum_e x_e(U,W)\right)K_J(U,W)\\
&=-e^{-\beta_N}\sum_e(D_{i,W}^j x_e)
\bigg[I_{J+1}(\beta_N)\frac{d}{dx_e}
 \operatorname{tr}_{(J+1)/2}(U_e^{-1}W_e)
+I_{J+2}(\beta_N)\frac{d}{dx_e}
 \operatorname{tr}_{J/2}(U_e^{-1}W_e)\bigg]
\prod_{f\ne e}k_J(x_f).
\end{aligned}
\tag{10}
\]

Here `x_e(U,W)=tr(U_e^{-1}W_e)/2`; the derivative acts on the original
two endpoint links, and the sum retains every affected factor.
The analogous expression for `K_J(W,V)` differentiates its first
argument. The signs in the following identity are fixed by the
original Haar integration by parts, equation (8) of the complete
transfer input:

\[
\begin{aligned}
&\bigl(K_J\{D_i^j,v_JF_m^{\mathrm{can}}[\lambda_b^j(x)]\}K_J\bigr)(U,V)\\
&=\int dW\,\bigl[
-(D_{i,W}^jK_J(U,W))v_J(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)K_J(W,V)\\
&\hspace{29mm}
+K_J(U,W)v_J(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
 D_{i,W}^jK_J(W,V)\bigr].
\end{aligned}
\tag{11}
\]

The derivative of the full density and source is retained by the
anticommutator on the left. Equation (11) is an exact rearrangement;
it does not discard those derivatives.

To recover the actual electric clover mark in (6), the expression
(11), multiplied by `1/beta_N`, must additionally include

\[
\begin{aligned}
\frac1{\beta_N}\int dW\,\bigg\{&
\left[D_{i,W}^jK_J(U,W)
-\beta_N\left(D_{i,W}^j\sum_e x_e(U,W)\right)K_J(U,W)\right]
v_J(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)K_J(W,V)\\
&-K_J(U,W)v_J(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)
\left[D_{i,W}^jK_J(W,V)
-\beta_N\left(D_{i,W}^j\sum_e x_e(W,V)\right)K_J(W,V)\right]
\bigg\}.
\end{aligned}
\tag{12}
\]

Multiply (12) by the original `(gamma_0 gamma_i)_{ab}`, sum over
`x,i,j,b`, and retain the outer `(v_JF_m^{can})^{1/2}` factors from
(6). Add the unchanged magnetic marked expression with `K_J` and
`v_J`. This is the complete derivative representation of (6).

Indeed, adding (12) to `(11)/beta_N` cancels the differentiated
finite kernels and leaves exactly

\[
\begin{aligned}
\int dW\,K_J(U,W)v_J(W)F_m^{\mathrm{can}}[\lambda_b^j(x)](W)K_J(W,V)
\left[-D_{i,W}^j\sum_e x_e(U,W)
+D_{i,W}^j\sum_e x_e(W,V)\right],
\end{aligned}
\tag{13}
\]

which is the original signed electric clover insertion multiplied by
the finite gauge kernels. Scalar factors in (13) commute with the
fermion source matrix; no spinor or color contraction is changed.
Substituting `K_J,v_J` into the old derivative mark without (12)
would give a different current and would not justify (8).

### A completed source-specific result: the corrected raw mark is nonzero

Use exactly the complete physical test families of the original
[electric commutator anchor](inputs/complete_electric_commutator_anchor.md),
Sections 1, 2 and 6. In that source, `f=tr_2(U_p)/2` is one original
spatial plaquette test function, `Omega` is the full canonical vacuum
test vector, and

\[
q_a(U)=F_m^{\mathrm{can}}\!\left[
\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)
\right]_a\Omega.
\tag{13a}
\]

The notation `q_a` is that inherited complete four-row source column;
it is distinct from the scalar character tail `q_{N,J}`. It is not
substituted for the physical current. The complete functions
`Omega`, `f Omega`, `q_a`, and `f q_a` have per-link highest weights
`0,1,25,26`, respectively. Every coefficient of these functions is
retained.

The derivatives of the two boundary characters in (10) have pure
representation labels `J+1` and `J` on their differentiated link:
an invariant derivative differentiates matrix coefficients within
the same representation. Hence every boundary matrix element in
(12) against these entire test functions is exactly zero by Haar
orthogonality. This uses `J>=228>26`, not a bound on their coefficients.
It does not assert that the boundary term vanishes for the physical
source or for general vectors.

For these four complete finite polynomials only, write `K_J^{-1}`
for the coefficientwise preimage under (5). All their original
coefficients lie at labels at most 26 and have strictly positive
convolution eigenvalues. These preimages exist and are finite-norm
physical functions. No inverse on the kernel of `K_J` is defined,
and no inverse of `T^{char,J}` is used.

The following paired matrix element therefore has its complete
boundary contributions zero, and its remaining complete magnetic
and derivative terms combine by the original scalar commutator:

\[
\begin{aligned}
&\sum_a\Big\langle
(v_JF_m^{\mathrm{can}})^{-1/2}K_J^{-1}q_a,
T_{\chi_a}^{\mathrm{char},J}
(v_JF_m^{\mathrm{can}})^{-1/2}K_J^{-1}(f\Omega)
\Big\rangle\\
&\quad-\sum_a\Big\langle
(v_JF_m^{\mathrm{can}})^{-1/2}K_J^{-1}(fq_a),
T_{\chi_a}^{\mathrm{char},J}
(v_JF_m^{\mathrm{can}})^{-1/2}K_J^{-1}\Omega
\Big\rangle\\
&=\frac2{\beta_N}\int dU\,v_J(U)\sum_a\|q_a(U)\|^2>0.
\end{aligned}
\tag{13b}
\]

The inner product is conjugate-linear in its first entry. The
commutator contains both ordered derivative terms, which give the
factor two. Scalar magnetic multiplication commutes with `f`, and
the complete density/source derivatives cancel only inside that
commutator. No term was removed from the raw marked current.

Strict positivity follows from `v_J>0` and the actual full-spinor
canonical anticommutation estimate in the anchor, equation (16):

\[
\sum_a\|q_a(U)\|^2
\ge
\frac{e^{-36N^3}(2591/2592)^{12N^3}}{4(m+7)}(1-f(U)^2).
\tag{13c}
\]

The right side is strictly positive on a nonempty open set of original
gauge fields. Thus (13b) proves that the **complete corrected raw
character mark is nonzero** on the same physical space for every
original mass and period. No conversion of (13c) into a bare-reference
normalization of a physical error is made.

This does not yet prove strict positivity in (8). The range of the
positive character transfer is `(v_JF_m^{can})^{1/2} ran K_J`.
The tests in (13b) need not lie in that range. Moreover the label
`J+1` electric boundary in (10) can take a raw marked kernel outside
that range. Nonzero raw marks alone therefore do not ensure that
both positive thermal powers in (8) leave a nonzero column.
An actual range-sensitive matrix element or the comparison below
is still required. No component outside that range is removed from
the physical source.

## 3. Three complete traces and a physical-current lower certificate

The inherited full-source identity is

\[
N^3 Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2.
\tag{14}
\]

Use (6), including its electric correction when written with
derivatives. Direct expansion of a Hilbert--Schmidt square gives

\[
\begin{aligned}
&\frac1{N^3}\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
-(T^{\mathrm{char},J})^{(t-2)/2}
T_{\chi_a}^{\mathrm{char},J}
(T^{\mathrm{char},J})^{(N-t-2)/2}
\right\|_2^2\\
&=Z_Nc_2(t)+\widehat c_2^{\mathrm{char},J}(t)\\
&\quad-\frac2{N^3}\operatorname{Re}\sum_a
\operatorname{Tr}_{\mathrm{physical}}\!\left[
T^{(N-t-2)/2}T_{\chi_a}^{\dagger}
T^{(t-2)/2}(T^{\mathrm{char},J})^{(t-2)/2}
T_{\chi_a}^{\mathrm{char},J}
(T^{\mathrm{char},J})^{(N-t-2)/2}\right].
\end{aligned}
\tag{15}
\]

Both original arc lengths remain in every term. The mixed factors in
the last line do not commute and are not reordered. The scalar real
part is retained. No equality between this mixed trace and a same-field
Pfaffian square is asserted.

The Hilbert-space triangle inequality applied to the complete four-row
columns now gives the genuinely same-current lower comparison

\[
\begin{aligned}
\sqrt{Z_Nc_2(t)}\ge{}&\sqrt{\widehat c_2^{\mathrm{char},J}(t)}\\
&-\left\{\frac1{N^3}\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
-(T^{\mathrm{char},J})^{(t-2)/2}
T_{\chi_a}^{\mathrm{char},J}
(T^{\mathrm{char},J})^{(N-t-2)/2}
\right\|_2^2\right\}^{1/2}.
\end{aligned}
\tag{16}
\]

If the explicitly displayed right side is proved positive, its square
is a lower bound for the **same original** `Z_Nc_2`. This criterion
uses neither a bare-reference scale nor the inherited extensive
absolute current lower bound. It is a sufficient certificate, not an
executed positive margin.

There is also a lower comparison that does not require evaluating the
full squared defect containing the unknown current. Cauchy--Schwarz
for the same two complete four-row columns gives, whenever the mixed
trace is nonzero,

\[
\boxed{
Z_Nc_2(t)\ge
\frac{\displaystyle
\left|\sum_a\operatorname{Tr}_{\mathrm{physical}}\!\left[
T^{(N-t-2)/2}T_{\chi_a}^{\dagger}
T^{(t-2)/2}(T^{\mathrm{char},J})^{(t-2)/2}
T_{\chi_a}^{\mathrm{char},J}
(T^{\mathrm{char},J})^{(N-t-2)/2}\right]\right|^2}
{N^6\widehat c_2^{\mathrm{char},J}(t)}.
}
\tag{16a}
\]

A nonzero mixed trace itself implies
`widehat c_2^{char,J}>0`; this follows from its Cauchy--Schwarz upper
bound by the two column norms. Thus a certified lower modulus for
this **same ordered mixed trace**, together with an upper bound for
the finite current center, would give an independent positive lower
bound on the original physical current. The numerator is the squared
complex modulus, not merely the squared real part. The mixed trace
has not been evaluated, so (16a) is an exact conditional comparison,
not an obtained numerical margin. This additional form was proposed
by the coordinating author `/root`; it adds no extra verification group.

For a normalized numerator/determinant error-Gram bound whose exact
denominator is `(Z_Nc_2)^4`, a certified positive right side of (16)
can be raised to the eighth power and used only in that bound's
denominator. The original physical normalization on its left remains
unchanged. The two physical histories remain independent.

Every exponent in (15)--(16) is positive on the original domain. For
odd `N`, some are half-integers; use the ordinary positive-operator
powers on the same full physical space, with zero raised to a
positive power defined as zero. No inverse of `T^{char,J}` appears.
For `6|N`, these half-arc powers are integers and the mixed trace
also has a direct concatenation of full and finite original kernels.
For odd `N`, (15) is still exact, but its mixed fractional powers
require their own controlled evaluation. No finite local tensor
evaluation of them has been performed.

The source-weighted Haar remainder

\[
\int dU\,[w(U)-w^{\mathrm{char},J}(U)]^2
|\widehat c_2(U;m)|^2
\tag{17}
\]

has two complete fermion copies on one auxiliary gauge history.
Equation (15) has a mixed trace of the original one-copy physical
source columns. Positivity of (14) does not identify these quantities
or give an unproved inequality between them. A source-weighted
calculation can use its own valid remainder bound; the alternative
trace certificate (16) requires the actual difference norm in (15).

## 4. Why a global transfer-order shortcut does not bound this source defect

The obstruction here concerns the actual original convolution, not a
different toy transfer. The infinite convolution has strictly positive
coefficient `2 exp(-beta_N) I_{n+1}(beta_N)/beta_N` at every label.
For a spatial elementary plaquette, multiply its normalized
gauge-invariant loop character of label `J+1` by the canonical vacuum.
This is a nonzero test vector in the original physical Hilbert space.
Its norm is one when the character has Haar norm one. The four loop
edges each carry label `J+1`; all other spatial links carry label zero.
Its exact full-convolution eigenvalue is

\[
\left[\frac{2e^{-\beta_N}I_{J+2}(\beta_N)}{\beta_N}\right]^4
\left[\frac{2e^{-\beta_N}I_1(\beta_N)}{\beta_N}\right]^{3N^3-4}>0,
\tag{18}
\]

whereas its finite-convolution eigenvalue is zero. Thus no inequality
`(1-epsilon)K <= K_J` with `epsilon<1` holds on that full physical
space. The vector tests an operator assertion; it is not substituted
for the original current, and no states are removed from any trace.

The full character transfer in (4) has the same limitation. At each
fixed original `N,m`, the multiplication `(v_JF_m^{can})^{1/2}` is
bounded and invertible because (3), compactness, and the original
canonical density bound give a positive minimum. Applying its inverse
only to the test vector in (18) gives a nonzero physical vector
annihilated by `T^{char,J}`. The original `T` is injective and positive,
so its quadratic form on this vector is strictly positive. Therefore
no global lower relative form comparison with positive coefficient
can hold between `T^{char,J}` and `T`.

This test does not use an inverse transfer or change the physical
source. It does not settle the much narrower marked-current estimate
in (16). That estimate may hold through the actual source's complete
matrix elements even when a bound on all physical vectors fails.
Its required input is an upper bound for the actual left side of
(15) strictly below the finite current center, or a nonzero certified
mixed trace and finite-center upper bound as in (16a). Both alternatives
retain the complete corrected marks. Such an input is not provided
by positive character coefficients, pointwise gauge-weight closeness,
or the known absolute current lower bound alone.

## 5. Contacts, executed checks, and acceptance

Mass differentiation must act on the full `F_m^{can}`, every coherent
source coefficient, and the outer factors in (6). Gauge derivatives
act on every factor in (10)--(13), including both boundary characters
and every source/density contact. The original point-split cubic
breaking insertion remains in the numerator calculation; the
current comparison does not delete or redefine it.

The accompanying exact verifier checks the complete two-boundary-term
scalar identity, the signs in the electric kernel correction, and the
three-trace identity on explicitly declared finite auxiliary full-spinor
columns with noncommuting positive transfers. It also checks the
one-link convolution normalization and source-file provenance.
These are algebra checks of the method, not evaluations of an original
physical center or its mixed trace.

An actual positive margin in (16) is unproved. The complete physical
mixed trace, a sufficiently small source-weighted remainder, signed
numerator endpoints and a determinant margin at their possible zeros,
or the original admissible small-ratio family, remain open. No new
completion credit is claimed. Ward, the ledger, and the criteria
remain unchanged at `1011/25=40.44`.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
