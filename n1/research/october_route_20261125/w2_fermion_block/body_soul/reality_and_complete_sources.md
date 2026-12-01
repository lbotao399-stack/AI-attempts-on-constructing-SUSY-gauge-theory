# Quaternionic reality and complete source transport for the October fermion block

Date: 25 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `body_soul` agent. This is a supporting mathematical packet
for W2, Issue #116, and an independent clarification of Proposition P.
Issue #115 remains owned by its announced Claude Code author/reviewer; this
packet does not claim or replace their W1 work.

Inputs: PR #124 at `17afe8b9a789252b287ff4faab11af546ad16052`,
`n1/research/october_recovery_20261125/ROUTE.md` and
`15_majorana_block.md` (N15); canonical Wilson input
`82be13a88f2fc0b8f30fa39f2201da0fc538b63f`,
`n1/research/stage30_20261124/wilson/exact_blocking.md` (EB).

## 1. Scope and unchanged conventions

The matrices `C`, `B`, `D_W`, `Q` and the spin ordering are those of
N15 §§1.2--1.4. In particular,

\[
 C=\sigma_1\otimes\varepsilon,\qquad
 B=C\gamma_5=-\mathbf1_2\otimes\varepsilon,\qquad
 \varepsilon=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
\]

\[
 \overline B=B,\quad B^T=-B,\quad B^2=-\mathbf1_4,
 \quad B^TB=\mathbf1_4,\quad B^TCB=C,\quad\det B=1.
 \tag{1}
\]

On each displayed fine or coarse space the corresponding matrix is the
site/colour identity tensored with this same spin matrix. All twelve
Majorana coordinates per physical site are retained. The thermal seam and
adjoint transport matrices are real and act on site/colour; they commute
with `B`. No fundamental centre sign is introduced into an adjoint transport.

For the **physical** fermion field normalization use EB (3), not N15's
unrescaled intermediate field:

\[
 K(\chi,\lambda;U)=3^{-6V_c}
 \exp\!\left[-\frac32
 \left(\chi-\frac{Q\lambda}{\sqrt3}\right)^T C
 \left(\chi-\frac{Q\lambda}{\sqrt3}\right)\right].
 \tag{2}
\]

`d_C lambda` and `d_C chi` have exactly the oriented normalization of EB.
The Gaussian in this step involves `M=D+Q^T Q`. The density may contain an
arbitrary even interaction `W`, with no body, and arbitrary original
Grassmann sources. `D` denotes the actual quadratic operator to which the
statement is applied; its use does not assert that an interacting output
is quadratic.

The algebra below requires `Q` real and spin independent, so
`Q C_f=C_c Q`, `Q B_f=B_c Q`, and `Q^T=Q^dagger`. It does **not** require
`Q Q^T=1`. Thus it applies to N15's shortest-path average without replacing
that average by a forest or silently changing the kernel normalization.

## 2. The natural reality map is an involution on the even algebra

Let `J` conjugate scalar coefficients and send each generator column to
`B` times that column, preserving multiplication order. This is the map
requested by the W1 reality problem. Directly from (1),

\[
 J^2\lambda_i=-\lambda_i,\qquad
 J^2(\lambda_{i_1}\cdots\lambda_{i_d})
 =(-1)^d\lambda_{i_1}\cdots\lambda_{i_d}.
 \tag{3}
\]

Consequently `J` is an antilinear involution on the **even** Grassmann
algebra. It is not an involution on the full algebra. Multiplying its action
on generators by a scalar phase does not fix this: the second application
multiplies that phase by its complex conjugate, while `B conjugate(B)=-1`.
This corrects the literal full-algebra wording in Issue #115's first
checkbox, without obstructing the even density argument.

Assume the actual matrix `M` obeys

\[
 (CM)^T=-CM,\qquad\overline M=BMB^{-1}.
 \tag{4}
\]

Then

\[
 B^T\overline{CM}B
 =B^TC\,\overline M B
 =B^TCB\,M
 =CM.
 \tag{5}
\]

Thus the quadratic Gaussian is `J` invariant. A linear change of the
integrated generators multiplies their top coefficient by `det B=1`;
therefore, for a polynomial in the integrated variables,

\[
 \int d_C\lambda\,JF
 =\overline{\int d_C\lambda\,F}.
 \tag{6}
\]

The denominator defining the normalized expectation is real and nonzero
under the gap condition below. Equations (5)--(6) give

\[
 \langle JF\rangle_M=\overline{\langle F\rangle_M}.
 \tag{7}
\]

In particular, for even `W` with `J W=W`, every term of the finite
series for `exp(-W)` is `J` invariant, and
`<exp(-W)>_M` is real. This proves the expectation part of `(R)` for that
explicit invariant class.

For complete sources, introduce one original source generator `eta` per
fine coordinate and let `J eta=B_f eta`; likewise `J chi=B_c chi`.
All source coefficients are retained. The source exponent has even total
degree and

\[
 J(\eta^T\lambda)
 =\eta^TB_f^TB_f\lambda=\eta^T\lambda.
 \tag{8}
\]

Integration in the fine variables commutes with `J` on the remaining
variables. Hence the full output is `J` invariant in the **joint** retained
and original-source algebra. Odd retained coefficients paired with odd
original-source coefficients must not be discarded or individually called
real: their quaternionic transformation is part of (8). Any finite family
of original source rows `F` is recovered by a linear substitution in this
complete source polynomial. The algebraic identity in §4 holds for arbitrary
`F`; a restricted source-row family has its own reality symmetry only if
that family is closed under the induced transformation.

The kernel (2) is invariant because `Q B_f=B_c Q` and `B_c^T C B_c=C`.
Real gauge integration therefore preserves this class. If its body is
positive, division by that real body and the terminating logarithm of a
body-one even polynomial preserve `J`. These are exact closure statements
for reality; they provide no analytic bound on the resulting interaction.

## 3. Accretivity fixes the oriented Pfaffian sign and gives a dimension-independent bound

Assume, in addition to (4),

\[
 \frac{M+M^\dagger}{2}\ge\gamma\mathbf1,\qquad\gamma>0.
 \tag{9}
\]

For every vector,

\[
 \gamma\|v\|^2\le\operatorname{Re}(v^\dagger Mv)
 \le|v^\dagger Mv|\le\|v\|\,\|Mv\|,
 \qquad\|M^{-1}\|\le\gamma^{-1}.
 \tag{10}
\]

This uses the Hermitian part and does not assume `M` is normal. Since
`C` is unitary, `||(CM)^{-1}|| <= gamma^{-1}` as well.

The Pfaffian transformation law and (4)--(5) imply

\[
 \overline{\operatorname{Pf}(CM)}
 =\operatorname{Pf}\!\left(B^{-T}(CM)B^{-1}\right)
 =\det(B)^{-1}\operatorname{Pf}(CM)
 =\operatorname{Pf}(CM).
 \tag{11}
\]

Along `M_t=(1-t)1+tM`,

\[
 \frac{M_t+M_t^\dagger}{2}
 \ge(1-t+t\gamma)\mathbf1>0,\qquad
 \left(\frac{\operatorname{Pf}(CM_t)}{\operatorname{Pf}(C)}\right)^2
 =\det M_t\ne0.
 \tag{12}
\]

The ratio is a real continuous polynomial in `t`, with value `1` at zero,
so it is positive at one. In particular the exact physical prefactor is

\[
 3^{-6V_c}\frac{\operatorname{Pf}(CM)}{\operatorname{Pf}(C)}>0.
 \tag{13}
\]

This is the oriented ratio of the existing convention. No positivity of
the physical `Pf(CD)` is assumed or inferred. The original and coarse
physical Pfaffians may vanish while (13) remains positive.

For an ordered subset of `2r` fine coordinates, Wick's formula gives the
Pfaffian of the corresponding principal submatrix of `(CM)^{-1}`. Each
singular value of that submatrix is at most `gamma^{-1}`. Therefore

\[
 \left|\langle\lambda_{i_1}\cdots\lambda_{i_{2r}}\rangle_M\right|^2
 =\left|\det\big((CM)^{-1}_{\{i_1,\ldots,i_{2r}\}}\big)\right|
 \le\gamma^{-2r},
\]

\[
 \boxed{\left|\langle\lambda_{i_1}\cdots\lambda_{i_{2r}}\rangle_M\right|
 \le\gamma^{-r}.}
 \tag{14}
\]

Odd moments vanish. The empty moment is exactly one. The saturated moment
is included. There is no pairing-factorial or volume factor in (14).

For the coefficient norm requested in W1,

\[
 \|F\|_h=\sum_I|F_I|h^{|I|},\qquad h\ge\gamma^{-1/2},
\]

the triangle inequality, (14), and the coefficient expansion of a product
give

\[
 |\langle F\rangle_M|\le\|F\|_h,\qquad
 \|FG\|_h\le\|F\|_h\|G\|_h,
\]

\[
 \left|\langle e^{-W}\rangle_M-1\right|
 \le\sum_{n\ge1}\frac{\|W\|_h^n}{n!}
 =e^{\|W\|_h}-1.
 \tag{15}
\]

The exponential in the Grassmann algebra terminates; the real scalar
exponential in the bound need not. Thus `||W||_h<log 2`, together with
`J W=W`, implies

\[
 \langle e^{-W}\rangle_M\ge2-e^{\|W\|_h}>0.
 \tag{16}
\]

This is a dimension-independent Gaussian estimate followed by a **global
interaction-norm hypothesis**. Its constants do not establish that the
actual extensive `W` has a volume-independent small global norm. Spatial
decay of the inverse is a separate W2 statement; connected local activity
summability is a separate W3/W5 obligation.

## 4. Exact physical source formula, including interactions

Here `F` is any finite matrix of original fine source rows, as in EB (6),
and odd `eta` is placed on the left. Put `M=D+Q^TQ`. The full exponent is

\[
\begin{aligned}
 &-\frac32\left(\chi-\frac{Q\lambda}{\sqrt3}\right)^TC
       \left(\chi-\frac{Q\lambda}{\sqrt3}\right)
       -\frac12\lambda^TCD\lambda+\eta^TF\lambda\\
 &=-\frac32\chi^TC\chi
   -\frac12\lambda^TCM\lambda
   +\sqrt3\lambda^TQ^TC\chi-\lambda^TF^T\eta.
\end{aligned}
 \tag{17}
\]

The Grassmann translation is

\[
 \lambda=\lambda'
       +\sqrt3M^{-1}Q^T\chi-M^{-1}C^{-1}F^T\eta.
 \tag{18}
\]

The three constant terms produced by completion of the skew Gaussian are

\[
 \frac32\chi^TCQM^{-1}Q^T\chi,
 \qquad\sqrt3\eta^TFM^{-1}Q^T\chi,
 \qquad-\frac12\eta^TFM^{-1}C^{-1}F^T\eta.
 \tag{19}
\]

For `D'=3-3QM^{-1}Q^T`, the complete identity is

\[
\begin{aligned}
 &\int d_C\lambda\ K(\chi,\lambda;U)
   e^{-\lambda^TCD\lambda/2+\eta^TF\lambda-W(\lambda)}\\
 &=3^{-6V_c}\frac{\operatorname{Pf}(CM)}{\operatorname{Pf}(C)}
   \exp\!\left[-\frac12\chi^TCD'\chi
     +\sqrt3\eta^TFM^{-1}Q^T\chi
     -\frac12\eta^TFM^{-1}C^{-1}F^T\eta\right]\\
 &\quad\times\left\langle
   e^{-W(\lambda'+\sqrt3M^{-1}Q^T\chi-M^{-1}C^{-1}F^T\eta)}
   \right\rangle_M .
\end{aligned}
 \tag{20}
\]

Both sides are finite polynomials in every original and retained source.
An additional spectator polynomial is translated by the same (18).
If `W` already has external-source coefficients, those external generators
are held fixed and only its integrated field is translated. No source
degree, contact, or saturation coefficient is removed.

No inverse of `D` or `D'` occurs. The only inverse is that of the actual
gapped fine matrix `M`. Setting `chi=eta=0` recovers precisely (13) times
`<exp(-W)>_M`. Integrating `chi` in (20) recovers the original complete
source polynomial, since the kernel has integral one. It is not permissible
to set retained sources to zero when asserting equality of retained-source
generating functions for two different block maps.

N15 (Q5) instead writes an unrescaled kernel with `b=1` and centre `Q lambda`.
For that kernel the coarse operator is `1-QM^{-1}Q^T`, the mixed source term
has coefficient `1`, and the scalar factor is the Pfaffian ratio without
`3^{-6V_c}`. The already stated N15 §6 remark relates it to (2) by
`chi_unrescaled=sqrt(3) chi_physical`. Its coarse quadratic and mass are
therefore multiplied by three when expressed in the physical field. This
conversion, including the Berezin Jacobian, must occur at each sub-step;
otherwise the physical `3^j` mass scaling in W4 is not the recursion being
studied.

## 5. A global near-one condition is not supplied by small local interactions

This exact auxiliary example has a normalized four-spin Gaussian with
`M=1` and the same `C` as (1). Its other colour copies, if included, are
independent normalized Gaussian factors. Thus it can retain all twelve
coordinates per site without changing the calculation.

For one spin copy, `Pf(C)=-1`, so

\[
 \left\langle\lambda_1\lambda_2\lambda_3\lambda_4\right\rangle_1=-1,
 \qquad
 \left\langle e^{-t\lambda_1\lambda_2\lambda_3\lambda_4}\right\rangle_1
 =1+t.
 \tag{21}
\]

With independent copies at `V` sites and
`W=t sum_x lambda_{x,1}lambda_{x,2}lambda_{x,3}lambda_{x,4}`,

\[
 \langle e^{-W}\rangle_1=(1+t)^V>0,
 \qquad\|W\|_{h=1}=V|t|.
 \tag{22}
\]

Every local term has norm `1/16` for `t=1/16`, but at `V=12`,

\[
 17^{12}=582622237229761
 >562949953421312=2\,16^{12},
 \qquad
 \left|\left(\frac{17}{16}\right)^{12}-1\right|>1.
 \tag{23}
\]

Hence `(Gamma)` and reality plus small local interactions do not imply the
printed global condition `(S)` uniformly in volume. This is an auxiliary
Gaussian/interaction example, not a Wilson-theory counterexample. Its body
is positive at every volume; it shows that global closeness to one is
stronger than the positivity actually required.

A suitable replacement for the positivity part is a real zero-free
interpolation `t -> <exp(-t W)>_M` on `[0,1]`, anchored at one. A proved
connected local expansion for its logarithm would provide such a result
and an extensive vacuum factor. No such expansion for the actual generated
Majorana interaction is proved by (14)--(16) or asserted here.

## 6. Exact replay and remaining estimate

`verify_reality_sources.py` uses rational arithmetic in `Q(i,sqrt(3))`:

- all 4,096 monomials of the joint 12-generator test algebra verify
  `J^2=(-1)^degree`;
- six full Gaussian source identities check the unrescaled and physical
  kernels separately, including a zero physical vacuum with a nonzero
  saturated original-source coefficient; the same six cases independently
  verify the complete translated quartic-interaction factor in (20);
- all 256 monomials of an eight-coordinate gapped Majorana Gaussian check
  (14), and twelve exact `J`-invariant quartic samples have real positive
  Gaussian expectation;
- `M=1+2 gamma5` gives oriented Pfaffian `-3` when the accretive gap is
  absent, demonstrating why reality alone is insufficient;
- (23) is checked with integers.

These are auxiliary algebra checks, not a simulation or proof of the
physical critical trajectory. The source identity and bounds above are
analytic finite-dimensional statements with explicit uniform constants.
For repeated physical blocking, reality and exact source transport compose,
but the actual next matrix must independently satisfy (9), and the actual
generated interaction must satisfy an appropriate local zero-free estimate.
Those quantitative admission conditions remain open. No milestone credit
or Lean verification is claimed by this supporting packet.
