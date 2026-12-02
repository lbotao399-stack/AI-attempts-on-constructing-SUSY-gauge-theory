# Initial complete residual bound at the original Ward clock

2 December 2026. Task cliff40-16, Issue 150, Wilson–Majorana B08.3.3.
Human operator: Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/transverse_bound`. The coordinator requested an actual finite
initial estimate at the prescribed clock, in addition to the separate
transverse sign criterion. Distinct review is recorded separately.

**Result.** The existing complete four-reader short-source and inverse-form
estimates imply an explicit finite initial residual bound at
`m=-1/2`, `beta=4 log N`, `t=N/3`, for every `3|N`, `N>=36`.
The derivative part costs an exponential in `N^3 log beta`; a direct
use of the long-time Gram floor would instead lose an additional
factor `N` in its exponent. The electric/magnetic comparison still
costs an exponential in `N^4 log beta`. The resulting upper bound
does not establish the required smallness or the original negative
Ward numerator. No score credit is requested.

All sources, spinor outputs, physical states, coherent contacts and
thermal orientations remain. Minimization below is only subtraction
of a scalar multiple of an exact null reader within the unchanged
quadratic sign identity. It does not change the field content,
probability law, clock or Ward weight.

## 1. Immutable source inputs

The [complete four-reader theorem][readers], equations (2)–(6),
bounds every source
\[
 \Phi_a=[(v_1I+v_3\gamma_0)\chi^E
             +(v_2I+v_4\gamma_0)\chi^B]_a
\]
with arbitrary complex field-independent coefficients. Its short-source
squared norm lies between
\[
 e^{-2400N^3}\beta^{-80N^3}\sum_{j=1}^4|v_j|^2
 \quad\hbox{and}\quad
 e^{200N^3}\sum_{j=1}^4|v_j|^2.
 \tag{1}
\]
Both complete inverse forms have the upper bound in (1).
Each unpropagated mean of
\(-\log(T/\|T\|_{\rm kin})\) is consequently at most
\[
 N^3(2640+80\log\beta).
 \tag{2}
\]
This is the source theorem's actual fixed-volume bound, including the
full canonical density. The source-plane proof, Section 6 of
[negative-mass coercivity][plane], gives the separate inverse-moment
and Jensen steps.

For each fixed source the original normalized form is
\[
 \langle\Phi,\Phi\rangle_s
 =\frac{\sum_a\|T^{(s-2)/2}T_{\Phi_a}
                  T^{(N-s-2)/2}\|_2^2}{N^3Z_N},
 \qquad 2\le s\le N-2 .
 \tag{3}
\]
The logarithm of (3) is convex in the real variable \(s\), because
(3) is the full positive ordered-pair spectral sum. The source and
every coefficient in it are held fixed while using this convexity.
No spatial or spectral restriction is imposed.

## 2. Two explicit ratios at the fixed initial clock

Normalize the entire positive transfer by its kinematic operator norm.
Its two nonnegative logarithmic energies have the separate means (2)
in the complete short-source weights. At \(t=N/3\), their combined
exponent is
\((t-2)(-\log(\lambda_r/\|T\|_{\rm kin}))
 +(N-t-2)(-\log(\lambda_s/\|T\|_{\rm kin}))\).
Jensen gives the lower bound
\[
\begin{split}
 N^3Z_N\langle\Phi,\Phi\rangle_t
 \ge{}& \|T\|_{\rm kin}^{N-4}
       \sum_a\|T_{\Phi_a}\|_2^2\\
 &{}\times
 \exp[-(N-4)N^3(2640+80\log\beta)] .
\end{split}
\tag{4}
\]
At either endpoint \(s=2,N-2\), the corresponding upper bound is
\(\|T\|_{\rm kin}^{N-4}\sum_a\|T_{\Phi_a}\|_2^2\).
Thus both endpoint-to-initial ratios are at most
\(\exp[(N-4)N^3(2640+80\log\beta)]\).

Convexity between \(2\) and \(t\), and separately between \(t\) and
\(N-2\), proves
\[
\boxed{\begin{split}
 \frac{\langle\Phi,\Phi\rangle_{t-2}}
      {\langle\Phi,\Phi\rangle_t}
 &\le
 \exp\!\left[
  \frac{2(N-4)N^3(2640+80\log\beta)}{N/3-2}
 \right],\\
 \frac{\langle\Phi,\Phi\rangle_{t+2}}
      {\langle\Phi,\Phi\rangle_t}
 &\le
 \exp\!\left[
  \frac{2(N-4)N^3(2640+80\log\beta)}{2N/3-2}
 \right].
\end{split}}
\tag{5}
\]
For example the first convex interpolation coefficient is exactly
\(2/(t-2)\); it is not \(2/t\).
No reflected-partner symmetry of a complex or reader-weighted source
is assumed. Both ratios concern the same fixed source in (3).

## 3. The derivative is evaluated at the original clock

The [complete temporal-padding theorem][padding] keeps the original
four-step centered difference
\[
 T_{\partial_0^c\Phi}^{(4)}
  =\frac12(T^2T_\Phi-T_\Phi T^2).
\]
Its cross terms give the exact identity
\[
 \|\partial_0^c\Phi\|_t^2
 =\frac14\left[
 \langle\Phi,\Phi\rangle_{t-2}
 +\langle\Phi,\Phi\rangle_{t+2}
 -2\langle\Phi,\Phi\rangle_t\right].
 \tag{6}
\]
Here the left side uses the original four-step padding, namely powers
\((t-4)/2,(N-t-4)/2\). All these powers are positive for the admitted
periods. Equation (6) is an identity for the initial derivative;
it does not relocate the derivative to either neighboring clock.

Combining (5)–(6) proves the actual initial bound
\[
\boxed{\begin{split}
 \frac{\|\partial_0^c\Phi\|_t^2}
      {\langle\Phi,\Phi\rangle_t}
 \le\frac14\bigg\{&
 \exp\!\left[
  \frac{2(N-4)N^3(2640+80\log\beta)}{N/3-2}\right]\\
 &+\exp\!\left[
  \frac{2(N-4)N^3(2640+80\log\beta)}{2N/3-2}\right]-2
 \bigg\}.
\end{split}}
\tag{7}
\]
The exact coefficient bounds, including the endpoint \(N=36\), are
\[
 \frac{2(N-4)}{N/3-2}\le\frac{32}{5},
 \qquad
 \frac{2(N-4)}{2N/3-2}<3.
 \tag{8}
\]
The second ratio is \(32/11\) at \(N=36\) and increases to \(3\).
Using \(32/11\) as its all-period upper bound would be incorrect.

## 4. The original fixed positive Ward weight

Suppose the actual original slopes satisfy
\(G_+>|\partial_0^c c_1|\), where \(G_+=-\partial_0^c c_2\).
The weighted norm uses exactly the matrix
\(G_+I+(\partial_0^c c_1)\gamma_0\) evaluated at the original clock.
Its current squared norm is the inherited
\(W=G_+c_2+(\partial_0^c c_1)c_1\).

The positive square root of this matrix is a real linear combination
of \(I,\gamma_0\), as displayed in the original orientation criterion.
Therefore
\([G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}\chi\)
is a complete four-reader source in (1). Its coefficient squared norm
is exactly \(2G_+\). The square root is frozen during (3)–(7).
It commutes with the marked derivative because it acts only on the
original output spinor and contains no integrated field.

Consequently (7) applies directly to
\[
 \frac{\|\partial_0^c\chi\|_{t,\,
       G_+I+(\partial_0^c c_1)\gamma_0}^2}{W}.
 \tag{9}
\]
There is no factor
\((G_++|\partial_0^c c_1|)/(G_+-|\partial_0^c c_1|)\).
This matters when the actual reader weight is poorly conditioned.

For the second complete source
\([G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
 \gamma_0(\chi^E-\chi^B)\),
the coefficient squared norm is also exactly \(2G_+\).
Use its upper bound (1), and use (1) and (4) for the first complete
source. All factors \(N^3Z_N,\|T\|_{\rm kin}^{N-4},2G_+\) cancel.
This proves
\[
\boxed{
 \frac{\|\gamma_0(\chi^E-\chi^B)\|_{t,\,
       G_+I+(\partial_0^c c_1)\gamma_0}^2}{W}
 \le
 e^{[2600+2640(N-4)]N^3}
 \beta^{80(N-3)N^3}.}
\tag{10}
\]
Every electric/magnetic interference term remains in the denominator.
The bound is finite at every admitted cutoff but is not uniform.

## 5. An explicit initial transverse upper bound at the prescribed coupling

The exact null-reader cancellation is
\[
 \left\langle\partial_0^c\chi,\,
 [G_+I+(\partial_0^c c_1)\gamma_0]\gamma_0\chi
 \right\rangle_t
 =G_+(\partial_0^c c_1)
  +(\partial_0^c c_1)(-G_+)=0 .
 \tag{11}
\]
The complete heavy residual is literally
\(\partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B)\).
Its exact native Wilson representation includes every spatial,
curvature, differentiated-density, cubic and required contact term.
No replacement of that full source is used.

Choosing the scalar subtraction coefficient zero, then applying the
triangle inequality to these two full columns, combines (7) and (10).
At the prescribed coupling the resulting actual initial bound is
\[
\boxed{\begin{split}
&\frac{\displaystyle
 \inf_{z\in\mathbb C}
 \|\partial_0^c\chi+\tfrac34\gamma_0(\chi^E-\chi^B)
                -z\gamma_0\chi\|_{t,\,
       G_+I+(\partial_0^c c_1)\gamma_0}^{\,2}}{W}\\
&\ \le
 \bigg[
 \frac12\bigg\{
 \exp\!\left[
  \frac{2(N-4)N^3(2640+80\log(4\log N))}{N/3-2}\right]\\
&\hspace{53mm}+
 \exp\!\left[
  \frac{2(N-4)N^3(2640+80\log(4\log N))}{2N/3-2}\right]
 -2\bigg\}^{1/2}\\
&\hspace{9mm}+\frac34
 e^{[1300+1320(N-4)]N^3}
 (4\log N)^{40(N-3)N^3}
 \bigg]^2 .
\end{split}}
\tag{12}
\]
The infimum is only over a field-independent complex scalar.
It removes an exactly invisible reader contribution from the
estimate, with the full original residual otherwise retained.

Equation (12) is an initial bound: its left side is at \(t=N/3\),
with the original frozen weight, source normalization and signed
gauge law. The right side is large and grows with \(N\).
In particular it supplies no inequality placing the left side below
\([G_+^2-(\partial_0^c c_1)^2]/(c_2^2-c_1^2)\), the separate sharper
sufficient transverse threshold. The actual slope inequality and
a small initial transverse bound remain open. Neither (12) nor
inward temporal contraction closes B08.3.3.

## 6. Exact checks and limitations

`verify_initial_complete_clock_bound.py` uses exact rational arithmetic
for complete finite positive-transfer fixtures with both arc weights,
all declared states, all four output rows and complex coherent source
coefficients. It separately checks the full padded derivative identity,
the integer-power form of both log-convex interpolation inequalities,
the coefficient cancellations in (9)–(10), the all-period rational
constants (8), and the concurrent improved derivative floor's Gram
identity. It verifies the immutable input bytes listed in
`initial_complete_clock_sources.json`.

The finite fixtures are algebra checks, not original interacting Haar
integrals. The infinite-dimensional statement follows from the complete
source-domain theorem, Hölder convexity and Jensen in Sections 1–3.
No numerical exponentiation of (12), interacting quadrature, formal
proof-assistant run or negative-numerator certificate is claimed.

[readers]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/reader_closed_current_gram.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[padding]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/temporal_source_transport/complete_temporal_source_padding.md
