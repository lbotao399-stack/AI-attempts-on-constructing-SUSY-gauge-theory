# Distinct review: sharp concave thermal envelope for the complete magnetic source

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Proposed theorem and primary derivation: ChatGPT, GPT-6 Astra Pro, `/root`.
Distinct mathematical and normalization review: ChatGPT, GPT-6 Astra Pro,
`/root/negative_endpoint`.
Issue 149, cliff40-15, original Wilson–Majorana B08.3.
Research input: `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`.

**Review decision:** the scalar concavity theorem, its physical
normalization, the complete-source Jensen bound, the replacement by
the original canonical anticommutation bound, and the rational tangent
construction are mathematically valid under the inherited complete
magnetic source theorem. The optional matrix extension is valid for
the complete real symmetric source Gram, with the qualifications in
Section 5. None of these estimates supplies a negative numerator,
positive determinant margin, or admissible tuning witness by itself.

## 1. The exact scalar envelope and its integral

For every real `t>1` and `0<a<1`, the proposed scalar function is

\[
f_t(a)=a\sinh\!\left[
\frac1t\operatorname{arcosh}\frac{1+a}{2a}
\right]\sqrt{\frac{1-a}{1+3a}}.
\tag{1}
\]

Put `u=arcosh((1+a)/(2a))` in this scalar verification only. Then

\[
a=\frac1{2\cosh u-1},\qquad
\sqrt{\frac{1-a}{1+3a}}=\tanh\frac u2,
\qquad
a\sinh u\tanh\frac u2=\frac{1-a}{2}.
\tag{2}
\]

For `0<alpha<1`, direct evaluation of a convergent positive
integral gives

\[
\frac{\sinh(\alpha u)}{\sinh u}
=\frac{\sin(\pi\alpha)}{\pi}
\int_0^\infty
\frac{z^\alpha}{z^2+2\cosh u\,z+1}\,dz.
\tag{3}
\]

One verification of the normalization avoids subtracting divergent
integrals: for `p>q>0`,

\[
\begin{aligned}
\int_0^\infty\frac{z^\alpha}{(z+p)(z+q)}\,dz
&=\frac1{p-q}\int_q^p\!ds
     \int_0^\infty\frac{z^\alpha}{(z+s)^2}\,dz\\
&=\frac{\pi}{\sin(\pi\alpha)}
     \frac{p^\alpha-q^\alpha}{p-q}.
\end{aligned}
\tag{4}
\]

The inner integral is
`s^(alpha-1) Gamma(1+alpha) Gamma(1-alpha)`;
Euler's reflection formula makes its coefficient
`pi alpha/sin(pi alpha)`. Taking `p=e^u`, `q=e^(-u)` proves
(3); at `u=0` continuity gives `alpha` on both sides. All these
integrals converge at both endpoints. Tonelli's theorem applies
in the first line because its integrand is positive.

Substitute `alpha=1/t` and (2) into (3). This proves the exact
integral representation

\[
\boxed{
f_t(a)=\frac{\sin(\pi/t)}{2\pi}
\int_0^\infty z^{1/t}
\frac{a(1-a)}{z+a(z^2+z+1)}\,dz.
}
\tag{5}
\]

The precise second derivative of the rational integrand is

\[
\boxed{
\frac{\partial^2}{\partial a^2}
\frac{a(1-a)}{z+a(z^2+z+1)}
=-\frac{2z(z+1)^2}{[z+a(z^2+z+1)]^3}<0.
}
\tag{6}
\]

Consequently `f_t` is strictly concave on `(0,1)`. Differentiation
under the integral is justified on every compact subinterval of
`(0,1)`: the derivatives have integrable power bounds at zero and
infinity. Alternatively, pointwise concavity can first be integrated
on finite intervals and then passed to the convergent integral.

At `a=1` the limiting value is zero. At `a=0`, the elementary bound

\[
0\le f_t(a)\le\frac12a^{1-1/t}(1+a)^{1/t}
\tag{7}
\]

follows from `tanh(u/2)<=1` and `e^u<=2 cosh u=(1+a)/a`.
It proves the limiting value zero for every `t>1`. Thus setting
`f_t(0)=f_t(1)=0` gives a continuous concave function on `[0,1]`.
The separate endpoint case `t=1` has `f_1(a)=(1-a)/2`; its
zero-endpoint value is different and must not be imported into
the `t>1` statement. The physical periods have `t>=12`.

## 2. Full physical thermal weights and the factor of two

The inherited [complete magnetic source theorem][source] gives
the full two-step mark

\[
T_{\chi_a^B}=T\widehat{\sum_x\chi_a^B(x)}T
\tag{8}
\]

and the exact complete coherent-adjoint relation. Summing all four
output spinors makes the squared matrix coefficient invariant under
exchange of two transfer eigenstates. For eigenvalues `r>s>0`,
the corresponding unordered pair has equal-time canonical weight

\[
\frac{r^{3t}+s^{3t}}{N^3Z_N}
\sum_a\left|
\left\langle r\left|
\widehat{\sum_x\chi_a^B(x)}\right|s\right\rangle
\right|^2.
\tag{9}
\]

Its selfcurrent and negative centered derivative, divided by
(9), are respectively

\[
a_t(x)=\frac{x^t+x^{2t}}{1+x^{3t}},\qquad
d_t(x)=\frac{x^{t-1}(1-x^2)(1-x^t)}{2(1+x^{3t})},
\qquad x=\frac sr.
\tag{10}
\]

The factor one half in `d_t` is necessary: it comes from the
centered difference. The two thermal orientations already occur
in (9) and the numerator of `a_t`; they must not be counted again.
With `u=-t log x`, equations (2) give

\[
d_t(x)=f_t(a_t(x)).
\tag{11}
\]

Every equal-eigenvalue term is retained. It has `a_t=1` and
`d_t=0`, and contributes its full amount to the equal-time budget.
Diagonal state labels have weight `r^(3t)`; distinct states with
the same eigenvalue are grouped once as in (9). This convention
preserves the complete original ordered sum exactly. Each state
pair retains its own common momentum, and no momentum channel or
spinor output is selected. If the transfer has a zero eigenvalue,
its pairing with a positive eigenvalue has the continuous endpoint
`a_t=0,d_t=0` for `t>1` and retains its full equal-time budget;
zero-zero pairs have zero thermal weight. This handles such states
without requiring an inverse transfer or deleting a state sector.

The total mass of the positive weights just described is exactly

\[
Q=\frac1{N^3Z_N}\operatorname{Tr}_{\mathrm{physical}}
\left[T^N\sum_a
\left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
\widehat{\sum_x\chi_a^B(x)}\right].
\tag{12}
\]

This is the equal-time moment of the actual original source under
the actual thermal trace. It is not a source-free partition or an
unweighted Haar norm. In the notation of the proposed theorem,
`b=<chi^B,chi^B>_t` and the derivative to be bounded are the
integrals of `a_t` and `f_t(a_t)` against these same weights.
Therefore `0<=b<=Q`, and scalar Jensen gives

\[
\boxed{
0\le-\partial_0^c\langle\chi^B,\chi^B\rangle_t
\le Q f_t(b/Q).
}
\tag{13}
\]

If `Q=0`, all quantities in (13) vanish and the right side has
that interpretation. In the original nonzero magnetic source
case, inherited strict derivative positivity gives `Q>0`.

## 3. Replacement by the proved canonical bound

The inherited complete four-spinor anticommutation calculation
proves

\[
Q\le M=\frac{24}{1+m}.
\tag{14}
\]

This replacement in the nonlinear envelope is justified, rather
than assumed. Direct differentiation of (5) gives

\[
\boxed{
f_t(a)-a f_t'(a)
=\frac{\sin(\pi/t)}{2\pi}
\int_0^\infty z^{1/t}
\frac{a^2(z+1)^2}{[z+a(z^2+z+1)]^2}\,dz>0
}
\tag{15}
\]

for `0<a<=1`. Thus the function `Q f_t(b/Q)` is increasing
in `Q` for each fixed `b>0`. Equations (13)–(15) give

\[
\boxed{\begin{aligned}
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
&\le Q f_t(b/Q)\le M f_t(b/M)\\
&=b\sinh\!\left[
\frac1t\operatorname{arcosh}\frac{M+b}{2b}\right]
\sqrt{\frac{M-b}{M+3b}}.
\end{aligned}}
\tag{16}
\]

The formula at `b=0` is its continuous zero value. At `b=M`
it is also zero. Every physical normalization in (16) agrees
with (8)–(12); the full original current is not replaced by `b`.

For each `a` in `[0,1]`, `f_t(a)` is strictly below the earlier
scalar constant

\[
\frac1{t+1}\left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
\tag{17}
\]

For interior values this follows directly from (10): the extra
factor `(1-x^t)/(1+x^(3t))` is strictly below one, and the maximum
of `x^(t-1)(1-x^2)/2` is exactly (17). The endpoints are zero.
Hence (16), even after the `Q` to `M` replacement, improves the
inherited scalar bound while retaining the actual magnetic
selfcurrent as an additional datum.

## 4. Rational supporting lines and sharpness

For any rational `0<x<1`, both values in (10) are rational and

\[
a_t'(x)=\frac{t x^{t-1}(1-x^{2t})}
{(1-x^t+x^{2t})^2}>0.
\tag{18}
\]

The tangent slope `h_t(x)=d_t'(x)/a_t'(x)` is therefore rational
at every integer `t`. Concavity proves the exact supporting-line
inequality

\[
\boxed{
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
\le h_t(x)b+[d_t(x)-h_t(x)a_t(x)]Q
\le h_t(x)b+[d_t(x)-h_t(x)a_t(x)]M.
}
\tag{19}
\]

The intercept is strictly positive by (15). The slope itself can
have either sign; its term cannot be discarded or reversed when
using (19). Dense rational choices of `x` recover the envelope
as the infimum of its supporting lines. No transcendental
evaluation is required for an individual rational certificate.

For fixed `Q` and `b`, equality in Jensen is obtained in the
abstract coherent thermal-weight class when all positive pair
weights have the same ratio `a_t=b/Q`. A single unequal-energy
pair already realizes this scalar equality. This establishes
optimality among bounds using only those two moments and the
complete pair relation (11). It does **not** assert that the
interacting Wilson–Majorana spectrum realizes a chosen pair,
that its canonical bound (14) is saturated, or that a physical
endpoint sign follows. Such claims would require additional
physical input.

## 5. Optional complete real matrix version

The root-proposed operator identity is correct. For each `z>0`,
put `e=z^2+z+1` in this algebraic statement. For a self-adjoint
matrix `A` with spectrum in `[0,1]`,

\[
\frac{A(I-A)}{zI+eA}
=-\frac A e+\frac{z+e}{e^2}I
 -\frac{z(z+e)}{e^2}(zI+eA)^{-1}.
\tag{20}
\]

All factors are functions of the same matrix, so the displayed
quotient is unambiguous. Inversion on positive matrices is
operator convex; its coefficient in (20) is negative. The
positive integral (5) therefore makes `f_t` operator concave.
An elementary verification of the needed inverse inequality
uses positive matrix weights summing to the identity and the
positive block matrix whose diagonal blocks are their weighted
arithmetic and reciprocal means, and whose off-diagonal blocks
are identities. Its Schur complement gives the inverse
inequality with the required direction.

There is a source-order qualification. For several real complete
coherent sources, the spinor Gram for a reversed state pair is
the complex conjugate of the original matrix. The **full real
symmetric mixed Gram** is pair-reversal invariant and positive;
that is the matrix relevant to the inherited real derivative
pairing. An arbitrary unsymmetrized complex mixed Gram does not
have the scalar pair identity (10) and cannot be substituted.

For the three original magnetic plane sources, retain all three
columns, all four spinor outputs, and every spatial/color cross
term of `B_m^(-1)`. Polarizing the exact full canonical
anticommutation formula shows that the real equal-time source
Gram is diagonal in the plane labels. Cubic spatial symmetry
makes its three entries equal to `Q/3`. Their common value is
positive because the full magnetic source has a strictly
positive derivative norm. Thus this application needs no
restriction to a smaller source space or removal of a null
direction. With the complete positive equal-time Gram denoted
by `Q`, and complete real selfcurrent and derivative Grams
denoted by `H` and `D` in the proposed matrix statement,

\[
D\preceq
Q^{1/2}f_t\!\left(Q^{-1/2}H Q^{-1/2}\right)Q^{1/2}.
\tag{21}
\]

This is a matrix Jensen consequence of the complete positive
pair weights. It is valid for the stated real source family.
No corresponding equal-time boundedness claim for the electric
canonical source is supplied here; the latter includes gauge
derivatives and must retain its own separate domain estimates.
The scalar original magnetic statement (16) does not require
that additional electric-source hypothesis.

## 6. Independent two-history ordinary magnetic product

The author additionally proposes applying the same theorem to the
complete tensor product of two independent physical histories.
This extension is valid. On the ordinary tensor Hilbert space take
the transfer `T tensor T` and all sixteen complete source outputs
obtained by tensoring each original magnetic output with each
original magnetic output. The unitary coherent-adjoint matrix is
the tensor product of the two original four-output matrices.
The full norm-symmetry hypothesis therefore remains valid.

The physical partition is exactly `Z_N^2`, the spatial divisor is
`N^6`, the equal-time source moment is `Q^2`, and the original
separated selfcurrent is `b(t)^2`. These equalities follow by
factoring the two complete traces; no state or common momentum
of one history is identified with that of the other. The operator
bound is the tensor product of the two original canonical bounds
and yields `M^2` after its exact spatial normalization.

Applying the scalar theorem with these complete product quantities
gives

\[
\boxed{\begin{aligned}
-\partial_0^c[b(t)^2]
&\le Q^2 f_t(b(t)^2/Q^2)\\
&\le b(t)^2\sinh\!\left[
\frac1t\operatorname{arcosh}\frac{M^2+b(t)^2}{2b(t)^2}\right]
\sqrt{\frac{M^2-b(t)^2}{M^2+3b(t)^2}}.
\end{aligned}}
\tag{22}
\]

The exact finite-difference identity is

\[
\boxed{
-\partial_0^c[b(t)^2]
=[-\partial_0^c b(t)]\,[b(t-1)+b(t+1)].
}
\tag{23}
\]

It is not the continuous-derivative expression `2 b(t)` times
the derivative. All four products of the two thermal orientations
are retained. Pairing the combined transfer eigenstates uses the
products of their respective eigenvalues and leaves each history's
own common momentum unchanged.

This is a valid independent-two-history bound. Sharpness in the
larger abstract coherent thermal-weight class does not establish
sharpness in the narrower factorized product-source class: even
one unequal-energy pair in each independent copy produces both
equal and unequal combined gaps. No latter sharpness assertion is
accepted here. The tensor product is an ordinary positive magnetic
selfcorrelation product. Its bound does not cover the signed
gamma-zero numerator or determinant products without a separate
source comparison.

## 7. Acceptance boundary

The reviewed theorem concerns the actual integrated magnetic
selfcurrent and derivative, with complete physical histories.
It is stronger than a local Haar estimate or a source-free norm
bound. It nevertheless remains an upper estimate for a positive
magnetic quantity. In particular the inherited complete-square
identity still gives a lower bound of the form

\[
A+C> -\frac14 Q f_t(b/Q),
\tag{24}
\]

whose right side is nonpositive. Without an additional signed
estimate, it does not make `A+C` positive on the original
numerator-zero set. Both original endpoint signs, actual
determinant exclusion, and the admissible residual sequence
remain separate obligations.

The root's author note `complete_magnetic_thermal_envelope.md`
was read from the new `b08_magnetic_thermal_envelope_20261201`
packet. Its scalar analytic formulas and physical normalization
agree with the independent checks above. Its separate numerical
constant `31/[5(1+m)t]` belongs to the separately reviewed paired
bound; this review does not replace that contribution's reviewer.
Four universal analytic identities were also checked by exact
symbolic algebra. They are verification, not extra primary method
groups or physical integral evaluations.

The final author proof, executable, and saved receipt were then
read and replayed independently. The executable returned success,
its standard error was empty, and its output was byte-identical
to the saved receipt. The two declared primary groups passed.
The reviewer replay adds zero primary groups. Final byte lengths,
SHA-256 bindings, runtime versions, scope, and the exact executed
command are in `final_thermal_envelope_review.json` and its
companion Markdown review. This is internal AI review, not
external human or formal proof certification.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md
