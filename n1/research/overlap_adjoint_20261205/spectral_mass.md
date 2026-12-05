# The complete overlap Pfaffian has nonnegative mass coefficients and exact index-controlled mass parity

Author: GPT-6 Astra Pro, agent `/root/overlap_measure`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`; task #305.

This note supplies a spectral consequence of the already-fixed complete
Majorana polynomial in [measure_and_chiral.md](measure_and_chiral.md).
It does not change the operator, measure, field content, source ordering or
gauge weight. Write `D` for that existing massless `overlap`, as in
`marked_locality.md`; the existing deformation remains `D_m=m+(1-m)D`.
For an eigenvalue `z`, `mult(z)` means its complex eigenspace dimension.
The product below runs once over each distinct eigenvalue with positive
imaginary part. `index(D)` is the trace
`Tr[chir(1-D)]`, already identified with the chiral kernel-dimension
difference in the measure note. Coefficients `[m^j]` are ordinary polynomial
coefficients, not new physical parameters.

## 1. Every individual eigenvalue has even multiplicity

Since `D=(1+chir polarity(H))/2` and `chir polarity(H)` is unitary, `D` is
normal and its eigenvalues satisfy

\[
|2z-1|=1,\qquad \operatorname{Re}z=|z|^2.
\]

The only real eigenvalues are zero and one. Nonreal eigenvalues occur in
conjugate pairs with equal multiplicity, because
`D^dagger=chir D chir` maps an eigenspace at `z` unitarily to that at
`conjugate(z)`.

There is a stronger degeneracy than conjugate pairing. At fixed real
adjoint links define the antiunitary operation on the complete vector space
by its actual action

\[
v\longmapsto\mathrm{chir}\,\mathrm{spinJ}\,\overline v.
\]

Both matrices are the original site/spin/color tensors. They are real,
commute, and have squares one and minus one respectively; hence applying
this operation twice gives `-v`.

If `Dv=zv`, normality also gives `D^dagger v=conjugate(z)v`. The reality
identity for `D` implies the same identity for its adjoint. Therefore

\[
\begin{aligned}
D\,\mathrm{chir}\,\mathrm{spinJ}\,\overline v
&=\mathrm{chir}\,D^\dagger\,\mathrm{spinJ}\,\overline v\\
&=\mathrm{chir}\,\mathrm{spinJ}\,
                       \overline{D^\dagger v}\\
&=z\,\mathrm{chir}\,\mathrm{spinJ}\,\overline v.
\end{aligned}
\]

Thus this antiunitary operation preserves each individual eigenspace,
including a nonreal eigenvalue's eigenspace. A nonzero vector and its image
are linearly independent: an identity `Av=c v` for an antilinear operation
with `A^2=-1` would give `-v=|c|^2 v`. The pair's span and its orthogonal
complement are both invariant. Repeating the argument proves that every
`mult(z)` is even. This is a full-space spectral proof, with no projection
or deleted field.

## 2. Exact mass polynomial with the existing global sign

For a conjugate eigenpair, expand its massive product:

\[
\begin{aligned}
[m+(1-m)z][m+(1-m)\overline z]
&=m^2+m(1-m)(z+\overline z)+(1-m)^2|z|^2\\
&=m^2+\{2m(1-m)+(1-m)^2\}|z|^2\\
&=m^2+(1-m^2)|z|^2\\
&=|z|^2+(1-|z|^2)m^2.
\end{aligned}
\]

A zero eigenvalue contributes `m`; an eigenvalue one contributes one.
The determinant therefore has the exact factorization

\[
\det D_m
=m^{\dim\ker D}
\prod_{\substack{z\in\operatorname{spec}(D)\\\operatorname{Im}z>0}}
\bigl[|z|^2+(1-|z|^2)m^2\bigr]^{\operatorname{mult}(z)}.
\]

Every exponent is even. The globally fixed polynomial Pfaffian is positive
for `m>0` and equals one at `m=1`. Its square identity then fixes its
factorization on that interval without choosing a new measure sign:

\[
\boxed{
\operatorname{Pf}(CD_m)
=m^{\dim\ker D/2}
\prod_{\substack{z\in\operatorname{spec}(D)\\\operatorname{Im}z>0}}
\bigl[|z|^2+(1-|z|^2)m^2\bigr]^{\operatorname{mult}(z)/2}.}
\]

Both sides are polynomials in `m`. Equality for every positive `m` therefore
proves equality for every real or complex `m` as a polynomial identity.
The interpretation as a positive measure remains restricted to real
positive mass and its massless limit.

For a nonreal spectral point, `0<|z|^2<1`. Consequently every coefficient
in every displayed factor is nonnegative. The full Pfaffian polynomial
has nonnegative real coefficients, degree at most `6|Lambda|`, and

\[
\sum_{j=0}^{6|\Lambda|}[m^j]\operatorname{Pf}(CD_m)
=\operatorname{Pf}(CD_1)=1.
\]

This conclusion holds separately at every admitted gauge field. It does
not require eigenvalue labels or multiplicities to remain constant as the
gauge field changes: the polynomial coefficients are globally defined by
the original Pfaffian.

## 3. Monotonicity and the exact negative-mass sign

The nonnegative coefficient statement implies every mass derivative of the
Pfaffian is nonnegative for `m>=0`, up to the polynomial's degree. In
particular,

\[
\operatorname{Pf}(CD_m)\ge\operatorname{Pf}(CD_0)\ge0
\quad(m\ge0).
\]

For `0<m<=1`, the coefficient sum and degree bound also give

\[
m^{6|\Lambda|}\le\operatorname{Pf}(CD_m)\le1.
\]

For `m>=1`, the same argument gives

\[
1\le\operatorname{Pf}(CD_m)\le m^{6|\Lambda|}.
\]

The exact factorization also specifies the sign for negative masses.
Every nonreal-pair factor is strictly positive at every real mass. Thus

\[
\operatorname{Pf}(CD_{-m})
=(-1)^{\dim\ker D/2}\operatorname{Pf}(CD_m)
\qquad(m\in\mathbb R).
\]

Write the chiral zero-mode dimensions explicitly. Their difference is the
index, and both are even by the earlier real-structure argument:

\[
\frac12\dim\ker D-\frac12\operatorname{index}(D)
=\dim\ker(D)_{\mathrm{chir}=-1}\ \in 2\mathbb Z.
\]

Hence the complete mass-parity identity is

\[
\boxed{
\operatorname{Pf}(CD_{-m})
=(-1)^{\operatorname{index}(D)/2}\operatorname{Pf}(CD_m).}
\]

For a negative nonzero real mass, this is the sign of the full nonvanishing
Pfaffian. The parity is exactly the finite axial Jacobian at
`alpha=pi/2`:

\[
\exp[-i\pi\operatorname{index}(D)/2]
=(-1)^{\operatorname{index}(D)/2}.
\]

This relation isolates the missing index issue. Index divisible by four
would make the vacuum polynomial even in mass on that component. An index
equal to two modulo four would make it odd. Neither positivity at positive
mass nor the factorization itself proves index divisible by four on the
complete admitted gauge set. No such sector is added or removed here.

## 4. The actual gauge integral inherits nonnegative coefficients

Let `Z_m` denote exactly the packet's unnormalized joint vacuum integral,

\[
Z_m=\int\prod_e dU_e\,\prod_p W_\beta(U_p)
                         \operatorname{Pf}(CD_m(U)).
\]

The gauge factor is independent of `m` and nonnegative. At every finite
lattice the degree is at most `6|Lambda|`, its coefficients are bounded
continuous functions on the support of the smoothly extended gauge weight,
and there are only finitely many coefficients. Coefficientwise integration
is therefore legitimate and gives

\[
[m^j]Z_m\ge0,\qquad
\sum_{j=0}^{6|\Lambda|}[m^j]Z_m
=Z_1=\int\prod_e dU_e\,\prod_p W_\beta(U_p)>0.
\]

In particular,

\[
0<Z_0\le Z_{m_1}\le Z_{m_2}
\qquad(0\le m_1\le m_2),
\]

where the strict massless anchor is the actual integrated theorem in
[quantitative_normalization.md](quantitative_normalization.md). Its lower
bound consequently holds for every real positive mass as well. For
`0<m<=1`, one also has

\[
m^{6|\Lambda|}Z_1\le Z_m\le Z_1.
\]

These statements keep the full original gauge integral; they are not a
change of its normalization. The individual ordered source minors need
not have nonnegative mass coefficients. No monotonicity of normalized
observables or source ratios follows from vacuum monotonicity alone.
Zero-mode-saturated coefficients remain those of the undivided source
polynomial, and the massless inverse pole remains a separate problem.

## 5. Scope

The new input is an exact all-background spectral mass-polynomial theorem,
including nonnegative coefficients, monotonicity of the actual vacuum
integral and index-controlled negative-mass parity. It strengthens finite
normalization and exposes how the finite axial Jacobian reappears in mass
continuation. It supplies no all-admissible index-`4Z` theorem, normalized
massless source bound, reflection-positivity theorem, renormalization-map
symmetry transport or continuum construction.
