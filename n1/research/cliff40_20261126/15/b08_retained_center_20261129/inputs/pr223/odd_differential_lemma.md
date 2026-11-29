# Odd first-order Haar operators with complete CAR coefficients

30 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/force_current_estimate`.
Task `cliff40-15`, original Wilson–Majorana construction.

This lemma supplies the operator estimate needed after the complete
Gaussian coefficient-locality calculation. It assumes that locality;
it does not establish it. All fermionic modes and every gauge variable
remain. Each source spinor output obeys the same estimate, and the
four-output estimate is obtained by summing the four inequalities.

## 1. Precisely stated coefficient hypotheses

Let the original skew Haar derivatives be indexed by `e`, including
their original generator label. They act on the full compact gauge
configuration space and trivially on the full fermionic Fock space.
There are at most `nu V` such derivatives, where `V=N^3` is the
spatial volume and `nu` is fixed. Their exact commutators are

\[
[D_e,D_f]=\sum_g c_{ef}^{\ g}D_g,
\qquad
\sup_g\sum_{e,f}|c_{ef}^{\ g}|\le c_{\mathrm{Lie}}.
\tag{1}
\]

For the original link derivatives only derivatives on the same link
have a nonzero commutator. The signs in (1) are the signs of the
chosen left or right Haar convention; the proof does not change them.

For each fixed source output, let `B_e` be a smooth odd multiplication
operator linear in the complete original annihilation and creation
operators. Its gauge coefficients commute with fermionic operators.
Write

\[
Q_0=\sum_e B_eD_e,
\qquad Q_0^\dagger=-\sum_e D_eB_e^\dagger.
\tag{2}
\]

All commutators `[D_e,B_f]` below are multiplication derivatives.
Assume the following constants are independent of `V` and the compact
gauge field:

\[
\begin{aligned}
\sup_e\|B_e\|&\le b,\\
\sup_e\sum_f\bigl|\{B_e^\dagger,B_f\}\bigr|
&\le b_{\mathrm{CAR}},\\
\sup_f\sum_e\|[D_e,B_f]\|&\le b_1,\\
\sup_e\sum_f\|[D_f,[D_e,B_e^\dagger]]\|&\le b_2.
\end{aligned}
\tag{3}
\]

The CAR anticommutator in the second line is a scalar multiplication
coefficient. Absolute value there is its scalar absolute value, not a
fermionic expectation. The whole matrix of these coefficients is
Hermitian and positive semidefinite: it is the Gram matrix of the
annihilation and creation coefficient rows. Its Schur norm is at most
`b_CAR`. The matrix may contain all sites and colors; it is not assumed
diagonal.

The locality theorem supplies (3) from summably decaying coefficient
rows and their first and second link derivatives. In particular the
last line is a sum over both endpoints of the second derivative at
the fixed first derivative `e`; a bound on just one differentiated
coefficient is insufficient.

## 2. Exact anticommutator, including every derivative term

On the full smooth gauge/Fock core, the exact divergence-form identity is

\[
\begin{aligned}
\{Q_0^\dagger,Q_0\}
={}&-\sum_{e,f}D_e\{B_e^\dagger,B_f\}D_f\\
&+\sum_{e,f}
\bigl([D_e,B_f]B_e^\dagger
      -B_e[D_e,B_f^\dagger]\bigr)D_f\\
&+\sum_{e,f}B_fB_e^\dagger[D_e,D_f]\\
&-\sum_{e,f}B_f[D_f,[D_e,B_e^\dagger]].
\end{aligned}
\tag{4}
\]

In particular its principal term in normal order is

\[
-\sum_{e,f}\{B_e^\dagger,B_f\}D_eD_f.
\tag{5}
\]

To verify every lower-order term, begin with

\[
\{Q_0^\dagger,Q_0\}
=-\sum_{e,f}D_eB_e^\dagger B_fD_f
 -\sum_{e,f}B_fD_fD_eB_e^\dagger.
\tag{6}
\]

The second ordered derivative product is exactly

\[
\begin{aligned}
D_fD_eB_e^\dagger
={}&B_e^\dagger D_fD_e
 +[D_f,B_e^\dagger]D_e
 +[D_e,B_e^\dagger]D_f
 +[D_f,[D_e,B_e^\dagger]].
\end{aligned}
\tag{7}
\]

Insert (7), use `D_fD_e=D_eD_f-[D_e,D_f]`, and rename `e,f`
only in the term with a final `D_e`. The first-order coefficient in
normal order becomes

\[
-\sum_{e,f}\bigl(
 \{[D_e,B_e^\dagger],B_f\}
 +B_e^\dagger[D_e,B_f]
 +B_e[D_e,B_f^\dagger]\bigr)D_f.
\tag{8}
\]

Moving the derivative of the scalar principal Gram coefficient into
the divergence in (4) gives its second line. This proves (4) directly.
Neither a coefficient derivative, a Lie bracket nor a second
coefficient derivative has been removed.

## 3. The quantitative form bound

For any smooth full gauge/Fock vector `psi`, the divergence term has
quadratic form

\[
\sum_{e,f}\langle D_e\psi,
   \{B_e^\dagger,B_f\}D_f\psi\rangle
\le b_{\mathrm{CAR}}\sum_e\|D_e\psi\|^2.
\tag{9}
\]

Its positivity and upper bound follow from the complete scalar Gram
matrix in (3), at each gauge field, and subsequent Haar integration.
This argument does not assume that the derivative vectors at distinct
links are independent.

The multiplication coefficient of each final `D_f` in the second
line of (4) has norm at most `2 b b_1`. Indeed
`[D_e,B_f^dagger]=[D_e,B_f]^dagger` for a skew derivative.
After applying (1), the coefficient of each derivative from the third
line has norm at most `b^2 c_Lie`. Therefore the absolute quadratic
form of both first-order lines together is at most

\[
\begin{aligned}
&(2bb_1+b^2c_{\mathrm{Lie}})
  \sqrt{\nu V}\,\|\psi\|
      \left(\sum_f\|D_f\psi\|^2\right)^{1/2}\\
&\qquad\le
\sum_f\|D_f\psi\|^2
+\frac{\nu V}{4}(2bb_1+b^2c_{\mathrm{Lie}})^2\|\psi\|^2.
\end{aligned}
\tag{10}
\]

The norm of the complete last line of (4) is at most `nu V b b_2`.
Combining all four lines gives the explicit estimate

\[
\boxed{\begin{aligned}
\|Q_0\psi\|^2+\|Q_0^\dagger\psi\|^2
\le{}&(b_{\mathrm{CAR}}+1)
        \sum_e\|D_e\psi\|^2\\
&+\nu V\left[
 \frac14(2bb_1+b^2c_{\mathrm{Lie}})^2+b b_2
 \right]\|\psi\|^2.
\end{aligned}}
\tag{11}
\]

The result holds for each output and its true formal adjoint. It does
not replace the derivative-source product by a product of scalar
norms before forming the complete anticommutator.

## 4. Odd cubic and linear multiplication terms

Let the remaining exact odd multiplication term be a sum of at most
`nu_0 V` local terms `R_x`. Each can contain all the linear and cubic
CAR monomials produced by the full Gaussian source and its contacts.
Suppose these terms have uniformly bounded norms and exponentially
small fermionic-support tails about `x`, uniformly in all gauge fields.

For two disjoint fermionic supports, odd CAR polynomials anticommute
exactly. Approximate `R_x` and `R_y` by their restrictions to balls of
radius `floor((dist(x,y)-1)/2)`. Their supports are disjoint. Restoring
the two tails gives an exponentially decaying bound for
`||{R_x^dagger,R_y}||`. On the periodic three-dimensional lattice its
sum over `y` is bounded independently of the period. Thus the exact
coefficient-locality estimates imply a finite constant `r_0` with

\[
\sup_x\sum_y\|\{R_x^\dagger,R_y\}\|\le r_0.
\tag{12}
\]

All gauge dependence is multiplication by scalar coefficient
functions, so it does not obstruct this fermionic graded-locality
argument. There is no assumption that the original gauge fields at
the two sites are statistically independent.

For `R=sum_x R_x`, the complete anticommutator gives

\[
\boxed{
\|R\psi\|^2+\|R^\dagger\psi\|^2
\le\nu_0 V r_0\|\psi\|^2,
\qquad
\|R\|\le\sqrt{\nu_0r_0}\,\sqrt V.
}
\tag{13}
\]

This includes cubic terms; no continuum coincident Fierz cancellation
is assumed. Applying the two-term squared norm inequality to the
complete `Q_0+R` and its adjoint, (11) and (13) give

\[
\begin{aligned}
&\|(Q_0+R)\psi\|^2+
  \|(Q_0+R)^\dagger\psi\|^2\\
&\le2(b_{\mathrm{CAR}}+1)\sum_e\|D_e\psi\|^2\\
&\quad+2V\left\{
\nu\left[\frac14(2bb_1+b^2c_{\mathrm{Lie}})^2+bb_2\right]
+\nu_0r_0\right\}\|\psi\|^2.
\end{aligned}
\tag{14}
\]

The original prefactor and the original finite spinor sums are restored
by literal multiplication and summation in the physical application.

## 5. Fixed local tests and actual thermal columns

For a bounded smooth multiplication test `g`, even or odd, assume

\[
\|g\|\le g_0,\qquad
\sum_e\|[D_e,g]\|^2\le g_1^2
\tag{15}
\]

uniformly in the volume and gauge fields. Since `D_e` is even,

\[
D_e(g\psi)=gD_e\psi+[D_e,g]\psi,
\qquad
\sum_e\|D_e(g\psi)\|^2
\le2g_0^2\sum_e\|D_e\psi\|^2+2g_1^2\|\psi\|^2.
\tag{16}
\]

Equations (14)–(16) apply directly to every local witness test
`I,f,A_alpha,fA_alpha` once its actual coefficient bounds are supplied.
No exchange of an odd test through an odd source is performed.

For the original normalized positive thermal state, apply (14) and
(16) to each actual physical input eigenvector and sum with its
actual positive thermal weight. Every intermediate output remains
in the full kinematic/Fock space. This gives a column estimate in
terms of the actual summed Haar energy and `V`. A thermal Haar-energy
bound is an additional input; this lemma does not identify it with
an unsewn conditional source norm or assert it from finite checks.

The core identities extend to the joint first-derivative form domain
by smooth-core approximation and (11)–(16). At each fixed regulator
the gauge manifold is compact and the complete Fock space is finite;
the constants displayed above, rather than this finite dimensionality,
are what make the estimate uniform.

## Exact algebra check

`verify_odd_differential_lemma.py` checks (4) on polynomial quaternion
coordinates with the actual three noncommuting SU(2) Haar vector fields,
the complete two-mode Fock algebra, all four spinor rows of the original
Majorana/Clifford dictionary and nonconstant coefficients. It checks
that deleting any of the Lie, first-coefficient-derivative or
second-coefficient-derivative lines changes the answer. A separate
four-mode calculation checks exact graded locality of two disjoint
cubic odd source polynomials. These are exact algebra checks, not a
verification of the uniform locality hypotheses or a physical thermal
integral.

Signed: `/root/force_current_estimate`, ChatGPT, GPT-6 Astra Pro.
