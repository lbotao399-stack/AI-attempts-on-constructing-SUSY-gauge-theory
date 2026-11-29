# A complete Haar remainder after exact fine elimination

Author: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
Input: PR 225, `478dbb65198ba7f5591d2a1bdc145ffc59a0edd2`.
Original theta-zero Wilson–Majorana B08.3; Issue 149.

This is a finite evaluation and error theorem, not an evaluated physical
center. It removes a fine hopping remainder by using the companion exact
factorization and bounds the remaining gauge integration. The physical
quadrature described below has not been executed. No endpoint sign,
determinant margin or tuned family is asserted.

## 1. Original polynomial and its degree in one link

Keep `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, and `beta_N=4 log N`.
All source normalizations and the oriented measure are those of
`inputs/current_and_ward.md`. The six original hatted readouts are
`hat c_i, hat s_i, hat tau_i`, `i=1,2`; the numerator and determinant are

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1.
\tag{1}
\]

A unit quaternion gives the four real coordinates of each original SU(2)
link. Its fundamental matrix entries are linear in these coordinates;
its adjoint matrix entries are quadratic. A fixed unoriented lattice edge
enters the skew fermion action as one bilinear between its two endpoint
Majorana fields. Its spin-color coefficient has rank six: the original
matrix `(1-gamma_mu)/2` has spin rank two and the full adjoint transport
has color rank three. The reverse hop supplies the transpose required
by skew symmetry, not an independent bilinear.

Consequently the seventh power of this edge bilinear vanishes in the
complete Grassmann algebra. Expanding its exponential, while retaining
all other links and all original variables, gives at most six adjoint
factors for this edge. Every full vacuum Pfaffian or complementary
Pfaffian source minor therefore has quaternion degree at most twelve
in each link separately. This is a polynomial statement on SU(2),
including singular full and retained matrices; it does not use a physical
inverse or restrict any original field.

Every clover leaf in a source has one fundamental factor for each of four
distinct edges. The probe leaves lie in slices `N-1,0,1`. The centered
sink leaves lie in slices from `t-2` to `t+2`. These link sets are
disjoint for the stated `N`. Thus each term of a complete two-source
readout has degree at most thirteen in any one link. Timeslice sums,
centered differences, both spinor contractions and every mass derivative
preserve this bound. A mass derivative inserts the complete even scalar
`Sigma=lambda^T C lambda/2`; it introduces no gauge coordinate.

For explicit evaluation of the original breaking insertion `B_0` the
safe bound is sixteen. To check this against the full formula, in
`R_product` the two transported factors cancel their common adjoint
transport by `Ad(U)^T Ad(U)=1`; each remaining term has at most one
adjoint transport and one clover factor on a link, hence degree three.
The Bianchi, force and `gamma(F) W lambda` terms have the same bound.
The point-split cubic term contains `X D_W` and, at its second endpoint,
one additional `Ad(U)^-1`; its degree is at most four. Multiplication
by the separated probe and complete Berezin extraction gives at most
`12+4=16`. The cubic term and all its four- and six-fermion mass contacts
remain. Ordered link derivatives preserve quaternion polynomial degree,
because a left-invariant derivative maps a quaternion coordinate to a
linear combination of quaternion coordinates.

The fine-block expression may contain intermediate inverse fine pivots.
Its complete source coefficient equals the original complementary
Pfaffian polynomial by exact Berezin integration. Thus this degree bound
holds for the full factored value, including at retained kernels.
It need not hold for its individual rational factors. Numerical or
symbolic evaluation must recombine those factors before invoking it.

## 2. Positive finite polynomial for the original gauge weight

Write `x_p=tr_2(U_p)/2`, so `-1<=x_p<=1`, and let `L` be the
nonnegative integer degree of the following gauge polynomial. This `L`
is not a fine hopping depth. There are exactly `6N^4` original plaquettes.
At the prescribed coupling,

\[
e^{-S_W/g_N^2}
=\prod_p e^{-\beta_N(1-x_p)},
\tag{2}
\]

\[
0<N^{-48N^4}\prod_p
\left[\sum_{k=0}^{L}\frac{[4\log N(1+x_p)]^k}{k!}\right]
\le e^{-S_W/g_N^2}\le1.
\tag{3}
\]

The prefactor is exact: `exp(-2 beta_N)=N^-8` for each plaquette.
No physical weight is replaced without its remainder. The lower finite
weight in (3) defines the evaluation centers, denoted by the superscript
`Haar,L` on the same original readouts. Both terms in each product (1)
are integrated separately before multiplication.

The six finite integrated readouts are real by the full Berezin
conjugation in equation (15) of the pinned
[shared signed estimate](../signed/inputs/shared_signed_current_error.md):
the matrix `gamma_1 gamma_3` preserves the charge pairing and both
spinor readout matrices, and has determinant one. Replacing only the
real scalar gauge weight preserves that argument. The complex source
coefficients themselves remain intact in the calculation below;
reality is not inferred from a positivity claim about them.

The positive Taylor remainder gives, for `y>=0`,

\[
0\le1-e^{-y}\sum_{k=0}^{L}\frac{y^k}{k!}
\le\frac{y^{L+1}}{(L+1)!}.
\tag{4}
\]

Apply (4) at every plaquette and use
`1-product(1-r_p)<=sum r_p` for `0<=r_p<=1`. The pointwise relative
error of (3) is at most

\[
6N^4\frac{(2\beta_N)^{L+1}}{(L+1)!}.
\tag{5}
\]

This bound includes every omitted gauge-action order and every original
link, not merely the fine links. The signed source and Pfaffian are
never replaced by their absolute values in the centers.

## 3. Exact positive Haar cubature of the complete finite center

Each link occurs in exactly six plaquettes. The polynomial in (3) has
degree at most `6L` in that link. Therefore the full six-readout integrands
have degree at most `13+6L`; the complete breaking-source and mass-contact
integrands have degree at most `16+6L`.

Here is an explicit positive one-link rule exact for all the quaternion
polynomials of degree at most `16+6L` just obtained. Parametrize the
original group by

\[
U=\begin{pmatrix}
\sqrt{s}\,e^{i\theta}&\sqrt{1-s}\,e^{i\phi}\\
-\sqrt{1-s}\,e^{-i\phi}&\sqrt{s}\,e^{-i\theta}
\end{pmatrix},\qquad
dH(U)=ds\,\frac{d\theta}{2\pi}\frac{d\phi}{2\pi}.
\tag{6}
\]

Thus `s` runs from zero to one and each angular coordinate runs through
one full period. Use `17+6L` equally spaced values for each angle, and
`ceil((18+6L)/4)` Gauss–Legendre nodes on `[0,1]`. The angular weights
are `1/(17+6L)` and the Gauss weights are normalized to sum to one.
All these nodes and weights are exact real algebraic numbers.

A monomial of degree at most `16+6L` has each angular frequency between
`-16-6L` and `16+6L`. The discrete sums annihilate precisely the nonzero
frequencies in this range. A surviving monomial has equal positive
and negative frequencies in each angle; it is a polynomial in `s`
of degree at most `8+3L`. The stated Gauss rule integrates
that degree exactly since

\[
2\left\lceil\frac{18+6L}{4}\right\rceil-1
\ge8+3L.
\tag{7}
\]

For completeness, Gauss exactness follows by division by its degree-`n`
orthogonal polynomial: every polynomial of degree at most `2n-1` is
that polynomial times a polynomial of degree at most `n-1`, plus a
remainder of degree at most `n-1`. Orthogonality annihilates the first
integral; interpolation gives the second. Each weight is the integral
of the square of the corresponding interpolation polynomial and is
strictly positive. Thus no unproved sign property of the physical
Pfaffian is used.

Taking the product of this rule over all `4N^4` links computes each
finite center exactly. Its unreduced node count is

\[
\left[
\left\lceil\frac{18+6L}{4}\right\rceil(17+6L)^2
\right]^{4N^4}.
\tag{8}
\]

One may instead contract exact Haar moments. If the powers of the four
quaternion coordinates are `2k_0,2k_1,2k_2,2k_3`, their normalized
moment is

\[
\frac{\prod_{j=0}^3(2k_j)!}
{4^{k_0+k_1+k_2+k_3}\,
 \prod_{j=0}^3 k_j!\,(k_0+k_1+k_2+k_3+1)!};
\tag{9}
\]

any odd coordinate power gives zero. Equations (6)–(9) are two exact
ways of evaluating the same complete finite polynomial. Neither means
that its physical value has already been calculated.

## 4. Error at the original complete-current denominator

Use the inherited bounds, with their original meanings,

\[
M=576N^2 10^{6N^4},\qquad
h=N^{-3}e^{-2200N^4}\beta_N^{-64N^4},\qquad
\widehat c_2=Z_Nc_2\ge h>0.
\tag{10}
\]

The pointwise complete unweighted two-source bound is at most `M`;
it follows from the full row norms and the complementary-Pfaffian norm
bound in the pinned input. Both weights in (2)–(3) lie between zero
and one, so all six exact and finite readouts have modulus at most `M`.
For each of these readouts (5) gives

\[
|\widehat a-\widehat a^{\mathrm{Haar},L}|
\le M\,6N^4\frac{(2\beta_N)^{L+1}}{(L+1)!},
\qquad a\in\{c_1,c_2,s_1,s_2,\tau_1,\tau_2\}.
\tag{11}
\]

For either two-product expression in (1), subtract one factor at a
time. Each product costs twice `M` times the error (11), and there are
two products. Both normalized errors therefore satisfy

\[
\boxed{
\frac{|P-P^{\mathrm{Haar},L}|}{(Z_Nc_2)^2},\quad
\frac{|\widehat\delta-\widehat\delta^{\mathrm{Haar},L}|}
{(Z_Nc_2)^2}
\le24N^4\left(\frac Mh\right)^2
\frac{(2\beta_N)^{L+1}}{(L+1)!}.}
\tag{12}
\]

The common denominator in (12) is the original exact `(Z_N c_2)^2`.
No finite vacuum partition is divided out. For sign or quotient
certification one may use the unnormalized centers and their common
raw error: this same positive denominator cancels exactly. A current
enclosure from (11) is available if a numerical normalized interval is
needed. Replacing the exact denominator by its finite value without
propagating its error is not authorized.

For a nonnegative integer `p`, an explicit sufficient degree is obtained
by taking `L+1` to be the ceiling of

\[
\frac{
N^4(4400+12\log10+128\log\beta_N)
 +(p+14)\log N+\log(24\cdot576^2)
}{3\log N}.
\tag{13}
\]

Indeed `log(N)^2<=N` for `N>=36`, and the expression in (13) is
at least `4400 N^4/(3 log N)`. Since `e<3`, it follows that
`(L+1)/(2 e beta_N)>=N^3`. Also
`(L+1)!>[(L+1)/e]^(L+1)` by integrating `log x` from one to `L+1`.
Thus

\[
\frac{(2\beta_N)^{L+1}}{(L+1)!}
<N^{-3(L+1)}.
\tag{14}
\]

Insert the exact expression for `M/h` from (10) in (12). Its logarithm,
before the last factor, is exactly the numerator in (13) minus
`p log N`. Equations (13)–(14) prove that both errors in (12) are
strictly less than `N^-p`, uniformly on the whole original mass cap.
They also imply that the finite `hat c_2` differs from its positive
original value by less than one quarter of that value. These are
error bounds, not lower bounds on either signed center.

## 5. A signed joint Gram for the remaining gauge error

The entrywise bound (12) need not discard the correlation between its
two errors. Here `hat a(U)` means the complete unweighted Berezin
polynomial of the indicated original readout, before its gauge
integration. Thus `P(U_1,U_2)` and `hat delta(U_1,U_2)` mean precisely

\[
\begin{aligned}
P(U_1,U_2)&=\widehat s_2(U_1)\widehat\tau_1(U_2)
             -\widehat s_1(U_1)\widehat\tau_2(U_2),\\
\widehat\delta(U_1,U_2)&=\widehat c_1(U_1)\widehat\tau_2(U_2)
             -\widehat c_2(U_1)\widehat\tau_1(U_2).
\end{aligned}
\tag{12a}
\]

The original signed Pfaffians and every source term are inside these
polynomials. The two original histories are still distinct.

Define the superscript `Haar` on the inherited Gram notation solely
by the following auxiliary full polynomial integral:

\[
\mathcal K^{\mathrm{Haar}}=
\operatorname{Re}\int dU_1dU_2
\begin{pmatrix}P(U_1,U_2)\\\widehat\delta(U_1,U_2)\end{pmatrix}
\begin{pmatrix}\overline{P(U_1,U_2)}&
\overline{\widehat\delta(U_1,U_2)}\end{pmatrix}.
\tag{12b}
\]

The real part retains the full complex polynomial and its conjugate;
it supplies the real bilinear form for the two real original outputs.
For every real two-entry vector its quadratic form is the integral
of an absolute square, so this matrix is positive semidefinite.
Its off-diagonal is signed, and is not replaced by its absolute value.

The original two-history weight minus the product of the two finite
weights (3) is nonnegative. By (5), its total mass and its pointwise
value are both at most
`2 * 6N^4 * (2 beta_N)^(L+1)/(L+1)!`. Apply Cauchy–Schwarz with
this positive gauge-weight difference, while retaining the full
signed source polynomials inside each factor. The first factor is
its total mass; bound the second weight pointwise by the same number.
This proves the matrix inequality

\[
\begin{pmatrix}
(P-P^{\mathrm{Haar},L})/(Z_Nc_2)^2\\
(\widehat\delta-\widehat\delta^{\mathrm{Haar},L})/(Z_Nc_2)^2
\end{pmatrix}
\begin{pmatrix}
(P-P^{\mathrm{Haar},L})/(Z_Nc_2)^2&
(\widehat\delta-\widehat\delta^{\mathrm{Haar},L})/(Z_Nc_2)^2
\end{pmatrix}
\preceq
\frac{4}{(Z_Nc_2)^4}
\left[6N^4\frac{(2\beta_N)^{L+1}}{(L+1)!}\right]^2
\mathcal K^{\mathrm{Haar}}.
\tag{12c}
\]

Using `h^4` instead of `(Z_N c_2)^4` on the right gives a conservative
certified bound with the same original normalization on the left.
Equivalently multiply the entire inequality by `(Z_N c_2)^4` and
apply the section certificate to the raw centers; the common positive
normalization cancels. No physical Pfaffian positivity is assumed.

For an explicit reuse calculation, brackets with the subscript `Haar`
in the next display mean the integral over all original links of the
two displayed complete unweighted polynomials in a single auxiliary
gauge history. They are not the original interacting expectation.
Multiplying out (12b) and using the independence of its two histories
gives every entry:

\[
\begin{aligned}
\mathcal K^{\mathrm{Haar}}_{11}={}&
\langle|\widehat s_2|^2\rangle_{\mathrm{Haar}}
\langle|\widehat\tau_1|^2\rangle_{\mathrm{Haar}}
+\langle|\widehat s_1|^2\rangle_{\mathrm{Haar}}
\langle|\widehat\tau_2|^2\rangle_{\mathrm{Haar}}\\
&-2\operatorname{Re}\left[
\langle\widehat s_2\overline{\widehat s_1}\rangle_{\mathrm{Haar}}
\langle\widehat\tau_1\overline{\widehat\tau_2}\rangle_{\mathrm{Haar}}
\right],\\
\mathcal K^{\mathrm{Haar}}_{22}={}&
\langle|\widehat c_1|^2\rangle_{\mathrm{Haar}}
\langle|\widehat\tau_2|^2\rangle_{\mathrm{Haar}}
+\langle|\widehat c_2|^2\rangle_{\mathrm{Haar}}
\langle|\widehat\tau_1|^2\rangle_{\mathrm{Haar}}\\
&-2\operatorname{Re}\left[
\langle\widehat c_1\overline{\widehat c_2}\rangle_{\mathrm{Haar}}
\langle\widehat\tau_2\overline{\widehat\tau_1}\rangle_{\mathrm{Haar}}
\right],\\
\mathcal K^{\mathrm{Haar}}_{12}={}&\operatorname{Re}\left[
\langle\widehat s_2\overline{\widehat c_1}\rangle_{\mathrm{Haar}}
\langle\widehat\tau_1\overline{\widehat\tau_2}\rangle_{\mathrm{Haar}}
-\langle\widehat s_2\overline{\widehat c_2}\rangle_{\mathrm{Haar}}
\langle|\widehat\tau_1|^2\rangle_{\mathrm{Haar}}\right.\\
&\left.\quad
-\langle\widehat s_1\overline{\widehat c_1}\rangle_{\mathrm{Haar}}
\langle|\widehat\tau_2|^2\rangle_{\mathrm{Haar}}
+\langle\widehat s_1\overline{\widehat c_2}\rangle_{\mathrm{Haar}}
\langle\widehat\tau_2\overline{\widehat\tau_1}\rangle_{\mathrm{Haar}}
\right].
\end{aligned}
\tag{12d}
\]

Exactly thirteen single-history bilinears suffice after reuse: six
real diagonal entries and seven potentially complex off-diagonal
entries. A product of two complete source polynomials carries two
complete fermion copies; it is not a one-copy replacement for the
physical source measure. The auxiliary norm inequality is the only
place where its gauge variables are shared.

Each bilinear in (12d) has per-link degree at most twenty-six.
The exact rule of Section 3 with seven Gauss nodes and twenty-seven
nodes in each angle therefore integrates it, using `7*27^2=5103`
nodes per link. This count is independent of the gauge Taylor degree;
its unreduced full-lattice tensor product is still enormous. None of
these physical bilinears has been evaluated in this packet. Thus
(12c) supplies a rigorous signed error-Gram construction, not an
evaluated off-diagonal or a physical sign certificate. Its use in
the companion exact zero-section formula remains conditional on the
actual centers and this matrix, or rigorous enclosures for them.

## 6. Source contacts and gauge-weight boundary terms

Exact fine elimination differentiates the entire original source
polynomial and all its fine Pfaffian factors. Retained kernels are
handled by complementary Pfaffians, as in the companion theorem.
The finite gauge weight is mass independent. Consequently mass
derivatives insert the full `Sigma` before integration; normalized
derivatives contain the same vacuum subtraction when the relevant
normalizing integral is nonzero. The target (12) never requires a
nonzero finite vacuum integral.

A finite gauge polynomial does not obey the original exponential
force relation by itself. To display the omitted contact exactly,
put `y_p=beta_N(1+x_p)` only in the next formula. For any original
left-invariant link derivative `X`,

\[
\begin{aligned}
&X\left(N^{-48N^4}\prod_p\sum_{k=0}^L\frac{y_p^k}{k!}\right)
-\beta_N\left(\sum_pXx_p\right)
 N^{-48N^4}\prod_p\sum_{k=0}^L\frac{y_p^k}{k!}\\
&\quad=-N^{-48N^4}\sum_p
 \beta_N(Xx_p)\frac{y_p^L}{L!}
 \prod_{q\ne p}\sum_{k=0}^L\frac{y_q^k}{k!}.
\end{aligned}
\tag{15}
\]

Terms with `Xx_p=0` vanish; no other term is discarded. For a single
unit color generator, `|Xx_p|<=1/2`, and six plaquettes contain the
link. The complete first-derivative weight error is consequently at
most the original weight times

\[
3\beta_N\left[
6N^4\frac{(2\beta_N)^{L+1}}{(L+1)!}
 +\frac{(2\beta_N)^L}{L!}\right].
\tag{16}
\]

Thus computing a finite Ward sum using the original physical gauge
force requires precisely the boundary term (15), together with all
source derivatives and cubic terms. Differentiating (15) gives any
further ordered gauge contacts. The exact Ward identity is recovered
only after restoring the enclosed full remainder. Neither an exact
Ward identity nor cancellation of a finite Ward sum supplies the
missing signed value of (1).

## 7. Reuse, scope and remaining obstruction

The same exact quadrature nodes may be reused for all source entries.
The products (1) are nevertheless products of separate integrals and
retain two independent histories; their squares retain four. No
same-history contraction replaces these products. On every node the
same fine factorization and complete retained source families can be
shared by direct Ward and BV. At retained kernels the full polynomial
source evaluation remains necessary on both routes.

The one-link cubature and its finite checks are a method result.
The physical count (8) is enormous, and no speedup over direct Ward is
claimed. The old hopping depth is no longer needed for the fine block,
but exact fine elimination does not calculate the remaining signed
Haar center. In particular (12)–(14) supply neither opposite signed
endpoint centers nor a determinant exclusion on their possible-zero
set. No physical `N=36` center and no asymptotic admissible mass
sequence were obtained. Accepted completion increment: zero.
