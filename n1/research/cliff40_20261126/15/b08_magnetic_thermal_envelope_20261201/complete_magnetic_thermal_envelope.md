# Exact magnetic thermal envelope at the actual correlation scale

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root.
Issue 149, task cliff40-15, original Wilson–Majorana B08.3.
Input: PR239, 9942eea8a4cdf52620a997b54ae41ccb4e47ddd1.
Distinct internal AI mathematical and physical-normalization review is separate.

The new bound uses the actual magnetic selfcorrelation at the original
separation. The complete transfer, partition, canonical magnetic source,
temporal images, all spatial/color cross terms and four spinor outputs remain.
The electric part and its mixed term remain in the determinant consequence.
No completion credit is claimed.

## 1. Complete physical statement

Keep
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,\qquad
g_N^2=1/\log N,\quad\beta_N=4\log N.
\tag{1}
\]
The pairing and centered derivative have the original normalization in
the [complete magnetic-source theorem][source]. Then
\[
\boxed{\begin{aligned}
0<&-\partial_0^c\langle\chi^B,\chi^B\rangle_t\\
\le{}&\langle\chi^B,\chi^B\rangle_t
\sinh\!\left[
\frac1t\operatorname{arcosh}
\frac{24+(1+m)\langle\chi^B,\chi^B\rangle_t}
     {2(1+m)\langle\chi^B,\chi^B\rangle_t}
\right]
\sqrt{\frac{24-(1+m)\langle\chi^B,\chi^B\rangle_t}
           {24+3(1+m)\langle\chi^B,\chi^B\rangle_t}}
<\frac{31}{5(1+m)t}.
\end{aligned}}
\tag{2}
\]
Here arcosh is the nonnegative inverse of cosh. Its argument is at least
one. The actual selfcorrelation is strictly between zero and
\(24/(1+m)\), as proved below. The final strict inequality uses the
separately reviewed [paired bound](complete_paired_magnetic_bound.md).

There is a sharper version before using the uniform canonical bound:
replace \(24/(1+m)\) in the right side by the actual equal-time square
\[
\frac1{N^3Z_N}\operatorname{Tr}_{\mathrm{physical}}\!\left[
T^N\sum_a
\left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
\widehat{\sum_x\chi_a^B(x)}\right].
\tag{3}
\]
This is a positive thermal trace in the same physical law, not the square
of a conditional signed Haar mean. It is finite by the original operator
bound. Equation (2) does not assert that its right side is small relative
to the full-current derivative.

## 2. Exact full thermal measure

For this proof only, write \(Q\) for the displayed scalar (3) and
\(b=\langle\chi^B,\chi^B\rangle_t\). They are values of the complete
observables, not altered sources. The full canonical anticommutation
identity in [the source][source], equations (7)–(8), gives
\[
0<Q\le\frac{24}{1+m}.
\tag{4}
\]
For complete transfer eigenstates with eigenvalues \(r>s>0\), set
\(x=s/r\). The inherited coherent adjunction makes the full four-output
squared matrix element invariant under exchange of these states. Its
contribution to \(Q\) is
\[
\frac{r^N+s^N}{N^3Z_N}
\sum_a\left|
\left\langle r\left|\widehat{\sum_x\chi_a^B(x)}\right|s\right\rangle
\right|^2.
\tag{5}
\]
The mark is exactly
\(T_{\chi_a^B}=T\widehat{\sum_x\chi_a^B(x)}T\).
Cancel only these already displayed powers against the original trace
exponents. Relative to (5), the selfcorrelation and its negative centered
derivative have the two exact scalar factors
\[
\frac{x^t+x^{2t}}{1+x^{3t}}
=\frac{x^t}{1-x^t+x^{2t}},
\qquad
\frac{x^{t-1}(1-x^2)(1-x^t)}{2(1+x^{3t})}.
\tag{6}
\]
Both arcs occur. The factor one half is the centered difference.
Equal-eigenvalue rows, including diagonals, have factors one and zero.
If a zero transfer eigenvalue occurs, its pair with a positive eigenvalue
has factors zero and zero, because \(t>1\); its canonical-square weight
is retained. Pairs of two zero eigenvalues have zero weight.

Every common momentum and every state in it occurs. The full row square
converges by (4). Thus (5), together with its equal-gap and zero-eigenvalue
rows, divided by \(Q\), is a probability measure for this spectral
calculation. This is a representation of the complete magnetic thermal
trace; the signed gauge integral has not been replaced by another law.

Put \(u=-t\log x\). The first factor of (6) is
\(a=(2\cosh u-1)^{-1}\); the second is
\[
f_t(a)=a\sinh\!\left[\frac1t\operatorname{arcosh}\frac{1+a}{2a}\right]
\sqrt{\frac{1-a}{1+3a}},\qquad0<a<1.
\tag{7}
\]
This dimensionless scalar function is used only for the comparison proof.
For \(t>1\), its continuous endpoint values are \(f_t(0)=f_t(1)=0\).
In the complete spectral probability measure,
\[
\frac bQ=\int a\,d\mu(a),\qquad
\frac{-\partial_0^c\langle\chi^B,\chi^B\rangle_t}{Q}
=\int f_t(a)\,d\mu(a).
\tag{8}
\]

## 3. Strict concavity from a positive integral

For \(0<\alpha<1\), \(u>0\),
\[
\frac{\sinh(\alpha u)}{\sinh u}
=\frac{\sin(\pi\alpha)}{\pi}
\int_0^\infty\frac{z^\alpha}{z^2+2z\cosh u+1}\,dz.
\tag{9}
\]
Here is a convergent derivation. Factor the denominator as
\((z+e^{-u})(z+e^u)\). For \(0<A<B\), write
\((z+A)^{-1}-(z+B)^{-1}=\int_A^B(z+s)^{-2}ds\).
Tonelli, the substitution \(z=sy\), and the Euler beta integral give
\[
\int_0^\infty z^\alpha[(z+A)^{-1}-(z+B)^{-1}]\,dz
=\frac{\pi(B^\alpha-A^\alpha)}{\sin(\pi\alpha)}.
\]
Indeed the inner integral is
\(s^{\alpha-1}\alpha\pi/\sin(\pi\alpha)\).
Dividing by \(2\sinh u\) proves (9). No divergent partial-fraction
integral is evaluated separately.

Set \(\alpha=1/t\). Since \(a(\cosh u-1)=(1-a)/2\),
\[
f_t(a)=\frac{\sin(\pi/t)}{2\pi}
\int_0^\infty z^{1/t}
\frac{a(1-a)}{z+a(z^2+z+1)}\,dz.
\tag{10}
\]
The complete rational integrand obeys
\[
\frac{d^2}{da^2}\frac{a(1-a)}{z+a(z^2+z+1)}
=-\frac{2z(z+1)^2}{[z+a(z^2+z+1)]^3}<0.
\tag{11}
\]
On every compact subinterval of \(0<a<1\), the differentiated integrands
have integrable bounds at zero and infinity. Thus \(f_t\) is strictly
concave there. Formula (7), or
\(a\sinh(u/t)\tanh(u/2)\), proves its endpoint continuity for \(t>1\).
It is therefore concave on all of \([0,1]\).

Jensen applied to every weight in (8) gives
\[
-\partial_0^c\langle\chi^B,\chi^B\rangle_t\le Q f_t(b/Q).
\tag{12}
\]
The inherited strict derivative implies nonzero unequal-gap weight;
hence \(0<b<Q\). For \(M\ge Q\), concavity and \(f_t(0)=0\) give
\[
f_t(b/M)\ge\frac QM f_t(b/Q),\qquad
Qf_t(b/Q)\le Mf_t(b/M).
\tag{13}
\]
Taking \(M=24/(1+m)\) proves (2)'s nonlinear estimate.
The maximum of \(f_t\) is one half the maximum of the scalar kernel
in the [paired theorem](complete_paired_magnetic_bound.md);
that theorem proves the last strict inequality of (2).

The envelope is sharp for the stated complete thermal-measure
comparison with fixed \(Q,b\): equality holds when every nonzero weighted
transition has the same eigenvalue ratio. A two-state four-output
norm-symmetric algebra fixture realizes each \(0<b/Q<1\).
This asserts sharpness of the comparison, not realization by the
physical Wilson transfer spectrum.

## 4. Rational tangent certificates

For integer \(t>1\) and rational \(0<x<1\), both factors in (6) are
rational. The derivative of the first is
\[
\frac{d}{dx}\frac{x^t}{1-x^t+x^{2t}}
=\frac{t x^{t-1}(1-x^{2t})}{(1-x^t+x^{2t})^2}>0.
\tag{14}
\]
For this certificate, let \(h\) be the derivative of the second factor
in (6) divided by (14). Concavity gives the exact physical inequality
\[
\begin{aligned}
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
\le{}&h\langle\chi^B,\chi^B\rangle_t\\
&+\left[
\frac{x^{t-1}(1-x^2)(1-x^t)}{2(1+x^{3t})}
-h\frac{x^t}{1-x^t+x^{2t}}
\right]\frac{24}{1+m}.
\end{aligned}
\tag{15}
\]
The bracket is positive. In (10), the corresponding integrand
\(f-af'\), before the positive prefactor and \(z^{1/t}\), is exactly
\[
\frac{a^2(z+1)^2}{[z+a(z^2+z+1)]^2}>0.
\tag{16}
\]
Therefore replacing \(Q\) by its upper bound is legitimate even for a
negative tangent slope. The infimum of (15) over rational \(x\in(0,1)\)
is the nonlinear right side of (2), by density and continuity.
A finite collection of tangents gives exact rational bounds on
interval-enclosed physical selfcorrelations. For a negative slope,
use the lower endpoint of the enclosed selfcorrelation.

This certificate is at the same physical mass and normalization.
No full physical integral or successful determinant exclusion has been
executed by evaluating the scalar tangents.

## 5. Both complete independent histories

The same proof applies on the full tensor-product physical Hilbert
space, with transfer \(T\otimes T\), original partition \(Z_N^2\),
spatial normalization \(N^6\), and the complete magnetic source tensor.
All sixteen output pairs occur. The canonical square is \(Q^2\), the
selfcorrelation is \(b(t)^2\), and the uniform square bound is
\(M^2=[24/(1+m)]^2\). The coherent norm symmetry is preserved by the
tensor product. Consequently
\[
\begin{aligned}
-\partial_0^c[b(t)^2]
&\le Q^2 f_t\!\left(\frac{b(t)^2}{Q^2}\right)\\
&\le b(t)^2\sinh\!\left[
\frac1t\operatorname{arcosh}\frac{M^2+b(t)^2}{2b(t)^2}
\right]\sqrt{\frac{M^2-b(t)^2}{M^2+3b(t)^2}}.
\end{aligned}
\tag{17}
\]
Here \(b(t)\) is exactly the original magnetic selfcorrelation defined
above. The derivative is the original centered difference at fixed
period. Its product rule is exactly
\[
-\partial_0^c[b(t)^2]
=[-\partial_0^c b(t)]\,[b(t-1)+b(t+1)].
\tag{18}
\]
Replacing the neighboring sum in (18) by \(2b(t)\) is not an identity.
For two different independent full histories the corresponding exact
product rule uses each history's arithmetic neighboring mean.

The spectral proof pairs the complete product eigenstates according
to their product eigenvalues. It retains all four products of the
original thermal orientations and each history's independent common
momentum. This is an ordinary positive magnetic product estimate.
It assigns no sign to a gamma-zero contraction, electric cross term,
or the original signed numerator. No sharpness within the narrower
factorized independent-source class is claimed for (17).

## 6. Verification and scope

The companion exact program checks (11), (14), (16), the full pair
kernels including equal gaps, rational tangent bounds on four-output
fixtures and exact equality at the matching two-state ratio. It also
checks the complete two-history product difference using independent
state sums before multiplication. These fixtures do not assign physical
transfer eigenvalues. The analytic proof above establishes all-cutoff
uniformity; the finite checks do not replace it.

The [determinant consequence](determinant_thermal_envelope_consequence.md)
retains the electric/magnetic cross term and shows precisely which
same-mass comparison would exclude a common numerator/determinant zero.
That comparison is unevaluated. No negative endpoint, admissible
critical mass, controlled residual sequence, compatible trajectory or
critical-source identification is asserted.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md

