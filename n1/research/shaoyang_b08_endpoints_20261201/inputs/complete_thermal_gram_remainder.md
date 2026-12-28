# Complete three-column thermal Gram and its finite current remainder

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Actual system: ChatGPT, GPT-6 Astra Pro.
Author: `/root/conditional_witness`; three-column common-momentum refinement:
`/root`. Internal AI research; no external human review is claimed here.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Input: `58e42f1cb86ce746158e9692ccaf0b878162cd7d`.

**Proved advance.** The complete signed numerator is bounded by the
product of the original electric/magnetic derivative-Gram determinant
and an explicit current variance. The latter costs exactly at most
`2 c2(t)/t` beyond the original derivative current; no shifted-time
current or inverse-transfer estimate is required. The full spinor
matrix `gamma_0`, every common momentum, both thermal orientations,
and electric-only transitions at zero full current remain. A sharper
one-sided electric-row bound retains the actual `G_+` rather than
minimizing it away. These bounds do not evaluate an anchor, bracket,
or determinant margin. The reviewed score remains `1011/25=40.44`.

## 1. The original rows and complete derivative form

Retain exactly
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\qquad \beta_N=4\log N.
\tag{1}
\]
The original transfer `T`, its positive eigenvalues `lambda_r`, the
complete marked columns `T_chi`, `T_chi^E`, `T_chi^B`, and the original
partition `Z_N` have their meanings in the [source theorem][source].
The full source identity is `T_chi=T_chi^E+T_chi^B`.
All complete marked columns contain both boundary orders and the
entire canonical density. No Pfaffian coefficient, singular chart,
Wilson/source/cubic contact, or transfer factor is changed.

Use the inherited notation
\[
\begin{aligned}
G_+&=-\partial_0^c c_2(t)>0,\\
A&=-\partial_0^c\langle\chi^E,\chi^E\rangle_t>0,\\
C&=-\partial_0^c\operatorname{Re}
             \langle\chi^E,\chi^B\rangle_t,\\
G_+&=A+2C-\partial_0^c\langle\chi^B,\chi^B\rangle_t.
\end{aligned}
\tag{2}
\]
The final magnetic term is positive. Its symbol is left explicit to
avoid confusing it with the spatial Wilson matrix `B_m`.
The [strict real derivative-Gram theorem][gram] proves
\[
A\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]-C^2>0.
\tag{3}
\]

For an unequal transition, order the complete eigenvalues as
`lambda_r>lambda_s>0` and use the already defined
`E_rs=log(lambda_r/lambda_s)>0`. In each complete common-momentum
block, the positive derivative weight is
\[
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2).
\tag{4}
\]
Both original thermal orientations have already been added in (4).
The undifferentiated weight is the same expression with
`sinh E_rs sinh(tE_rs/2)` replaced by `cosh(tE_rs/2)`.
Equal-eigenvalue ordered pairs retain their complete undifferentiated
weight in `c2(t)` and have centered derivative zero. They are assigned
zero in every derivative sum below, exactly as in the original trace.

No spatial-parity basis change is needed. Keep every original common
momentum `p` and the complete four-spinor matrix elements
\[
\langle r|T_\chi|s\rangle,\qquad
\coth(tE_{rs}/2)\gamma_0\langle r|T_\chi|s\rangle,\qquad
\langle r|T_{\chi^E}|s\rangle.
\tag{5}
\]
The middle expression is used only inside this quadratic estimate.
It does not replace a physical source. The full matrix `gamma_0`
satisfies `gamma_0^dagger=gamma_0` and `gamma_0^2=I_4`; neither of its
eigenspaces is selected. If the first matrix element is zero, the
third remains in its complete norm. No current matrix element is
divided out. At exactly equal eigenvalues the auxiliary middle
column is assigned zero. Its value is not defined by a continuous
extension of `coth`; all derivative weights there are exactly zero,
while the original ordinary current contribution is fully retained.

## 2. Exact thermal cancellation and the sharp constant

The middle squared norm in (5), summed with (4), is exactly
\[
\begin{aligned}
G_+&+
\frac1{N^3Z_N}\sum_p
\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
4(\lambda_r\lambda_s)^{(N-4)/2}
\cosh(tE_{rs}/2)
\frac{\sinh E_{rs}}{\sinh(tE_{rs})}
\|\langle r|T_\chi|s\rangle\|^2.
\end{aligned}
\tag{6}
\]
Indeed, the exact scalar identity is
\[
\sinh E\,\tanh(tE/2)\coth^2(tE/2)
=\sinh E\,\tanh(tE/2)+\frac{2\sinh E}{\sinh(tE)}.
\tag{7}
\]
All source contractions, the original `N^3 Z_N`, and both thermal
orientations are identical on the two sides. Equation (7) is used
only at positive gap; the equal-gap derivative contribution is zero,
not the continuous extension of its second term.

For every `E>0` and the admitted integer `t>=12`,
\[
0<\frac{2\sinh E}{\sinh(tE)}<\frac2t.
\tag{8}
\]
One direct proof retains the entire finite geometric sum:
\[
\frac{\sinh(tE)}{\sinh E}
=\sum_{j=0}^{t-1}e^{(t-1-2j)E}>t.
\tag{9}
\]
Pair the `j` and `t-1-j` terms. Every pair is
`2 cosh((t-1-2j)E)>=2`; at least one is strictly greater than two.
If `t` is odd, the unpaired middle term is exactly one. This proves
(9) for both admitted parities. The constant cannot be decreased:
\[
\lim_{E\downarrow0}\frac{2\sinh E}{\sinh(tE)}=\frac2t.
\tag{10}
\]

The extra complete sum in (6) is therefore strictly less than
`2 c2(t)/t`. This uses only the actual full current: its positive-gap
weight is a part of its total, while all equal-gap weight is still
included on the right. Strictness follows from `G_+>0`, so some
positive-gap full-current weight is nonzero. Thus
\[
\text{the complete middle squared norm in (5)}
<G_++\frac{2c_2(t)}t.
\tag{11}
\]
This also proves its finiteness. The other two complete norms and
all mixed entries are finite by the original source theorem.
Consequently Cauchy–Schwarz and the following full sums are justified
without a lower gap or an inverse power of the full transfer.

## 3. The complete three-column quadratic form

For every three real coefficients, form the corresponding linear
combination of the three complete spinor columns (5), take its
squared spinor norm, multiply by (4), and sum over every common
momentum and every transition. The result is nonnegative. The
[original mixed spectral identities][longitudinal] identify the
off-diagonal entries as
\[
\partial_0^c c_1,\qquad A+C,\qquad \tau_2.
\tag{12}
\]
In particular the `coth` in the middle column cancels the `sinh`
of the paired thermal weight before each mixed entry is taken.
The real part is retained in each mixed full-spinor contraction.

Replacing only the middle squared norm by its upper bound (11)
adds a positive real square to that quadratic form. It follows that
the complete real matrix
\[
\begin{pmatrix}
G_+&\partial_0^c c_1&A+C\\
\partial_0^c c_1&G_++2c_2(t)/t&\tau_2\\
A+C&\tau_2&A
\end{pmatrix}
\quad\text{is positive semidefinite.}
\tag{13}
\]
This matrix is an estimate of complete integrated source contractions.
No finite matrix is being substituted for the physical transfer or
the physical field integral.

Expand its determinant and multiply by the positive `G_+`:
\[
\begin{aligned}
0\le{}&G_+\det\begin{pmatrix}
G_+&\partial_0^c c_1&A+C\\
\partial_0^c c_1&G_++2c_2/t&\tau_2\\
A+C&\tau_2&A
\end{pmatrix}\\
={}&\left[G_+\left(G_++\frac{2c_2}t\right)
-(\partial_0^c c_1)^2\right]
\left[G_+A-(A+C)^2\right]\\
&-\left[G_+\tau_2-(\partial_0^c c_1)(A+C)\right]^2,\\
G_+A-(A+C)^2
={}&A\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]-C^2.
\end{aligned}
\tag{14}
\]
The unchanged longitudinal identity is
\[
\frac{P}{Z_N^2}=G_+\tau_2-(\partial_0^c c_1)(A+C).
\tag{15}
\]
The products in (14)–(15) retain the two independent physical
histories. Taking square roots gives the physical bound
\[
\boxed{\begin{aligned}
\frac{|P|}{Z_N^2}
\le{}&\left\{
\left[G_+^2+\frac{2c_2G_+}t-(\partial_0^c c_1)^2\right]
\left[A\bigl(-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr)-C^2\right]
\right\}^{1/2}.
\end{aligned}}
\tag{16}
\]
Both factors are nonnegative; the first is in fact strictly positive
after (11), and the second is strictly positive by (3).
The normalized statement keeps the same actual current exactly:
\[
\boxed{\begin{aligned}
\frac{|P|}{(Z_Nc_2)^2}
\le{}&\left\{
\left[\left(\frac{G_+}{c_2}\right)^2+
\frac{2G_+}{tc_2}-\left(\frac{\partial_0^c c_1}{c_2}\right)^2\right]
\left[\frac{A}{c_2}
\frac{-\partial_0^c\langle\chi^B,\chi^B\rangle_t}{c_2}
-\left(\frac C{c_2}\right)^2\right]
\right\}^{1/2}.
\end{aligned}}
\tag{17}
\]
Thus the exact conditional interval for `tau_2` is centered at
`(partial_0^c c1)(A+C)/G_+`, with radius equal to the right side
of (16) divided by `G_+`. Both interval endpoints are rigorous
one-sided bounds. Their center and the complete derivative-Gram
determinant still require physical evaluation to infer a sign.

The earlier [conditional covariance estimate][conditional] uses a
complete electric Gram deficit and, for its gamma-weighted factor,
neighboring ordinary currents. Equations (7)–(17) instead retain
the full three-column determinant and bound its exact additional
thermal term by `2 c2/t`. They need no parity conditioning and no
current-matrix-element ratios. All electric norm at zero full-current
matrix elements remains in `A`; the cancellation in (14) is an exact
Gram determinant, not omission of those entries.

A useful weaker corollary eliminates the separate electric norm.
The complete identity
\[
\begin{aligned}
A\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]-C^2
={}&G_+\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
-\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t+C\bigr]^2\\
\le{}&G_+\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\end{aligned}
\tag{17a}
\]
together with the inherited magnetic bound (19) gives
\[
\boxed{
\frac{|P|}{(Z_Nc_2)^2}
<\left\{
\frac{156}{25(1+m)t c_2}\frac{G_+}{c_2}
\left[\left(\frac{G_+}{c_2}\right)^2
+\frac{2G_+}{tc_2}-\left(\frac{\partial_0^c c_1}{c_2}\right)^2\right]
\right\}^{1/2}.}
\tag{17b}
\]
This uses only original full-current readouts after the stated
magnetic upper bound. It is weaker than (17) and supplies no sign.

## 4. One-sided electric-row bound with its actual current retained

The complete derivative form applied to `chi` and `chi^B` gives
\[
\begin{aligned}
A+C
&=G_++\partial_0^c\operatorname{Re}
                   \langle\chi,\chi^B\rangle_t,\\
A+C
&\ge G_+-\sqrt{G_+
       \bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]}.
\end{aligned}
\tag{18}
\]
The [complete magnetic row budget][bands], with both thermal
orientations retained, is
\[
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{156}{25(1+m)t}.
\tag{19}
\]
Consequently the one-sided actual-current bound is
\[
\boxed{\begin{aligned}
A+C&>G_+-\sqrt{\frac{156G_+}{25(1+m)t}},\\
\frac{A+C}{c_2}
&>\frac{G_+}{c_2}
-\sqrt{\frac{156}{25(1+m)t c_2}\frac{G_+}{c_2}}\\
&\ge\frac{G_+}{c_2}
-\sqrt{\frac{1213056}{64775N c_2}\frac{G_+}{c_2}}.
\end{aligned}}
\tag{20}
\]
The last inequality uses only `t=N/3` and `1+m>=2591/2592`.
In particular the actual, still unproved condition
\[
G_+\ge\frac{156}{25(1+m)t}
\tag{21}
\]
would imply `A+C>0`. Equation (21) is not asserted for the physical
family. It is not supplied by strict positivity of `G_+`.

Minimizing the first right side of (20) over all positive `G_+`
recovers the older negative constant exactly:
\[
G_+-\sqrt{\frac{156G_+}{25(1+m)t}}
=\left(\sqrt{G_+}-\frac12
\sqrt{\frac{156}{25(1+m)t}}\right)^2
-\frac{39}{25(1+m)t}.
\tag{22}
\]
Thus the previous negative row bound discarded precisely the actual
current information now visible in (20). This observation does not
supply a positive value for that current.

## 5. Remaining acceptance and verification scope

Equations (16)–(20) bound the entire original source after complete
integration. They do not bound omitted source coefficients: none are
omitted. They also do not infer a sign from positivity alone. The
actual same-mass quantities in the right sides remain to be evaluated
or estimated relatively. On `P=0`, the unchanged relation is
\[
\frac{\widehat\delta}{(Z_Nc_2)^2}
=\frac W{c_2^2}\frac{A+C}{G_+}.
\tag{23}
\]
No signed anchor, same-mass endpoint bracket, nonzero row at every
possible numerator zero, or original admissible sequence with
`N|P/widehat delta|` tending to zero is established here. Here
`W=c1 partial_0^c c1-c2 partial_0^c c2>0` and
`widehat delta=Z_N^2 delta` are the inherited quantities.

The complete gamma-zero two-history gap-square mismatch is untouched.
It is a different signed contraction and cannot be removed using
`P=0`. The original and staggered spatial probes retain their own
complete momentum selection rules; (13)–(23) concern the original
current and its actual `c2`, without substituting the staggered
response. The full Pfaffian, contacts, coupling, two arcs, independent
histories, direct Ward workstream, and ledger remain unchanged.

`verify_thermal_gram_remainder.py` verifies the independent polynomial
determinant identity, the exact two-orientation weights and thermal
cancellation at even and odd admitted periods, and complete
four-spinor Gram fixtures. Its full off-diagonal `gamma_0` is an
involution; both gamma signs, zero-gap current weight, and nonzero
electric norm at zero full current are present. The fixtures are
finite algebra checks, not physical eigenvalues or evaluated Haar
integrals. The all-period inequality and sharp constant are proved
analytically in (8)–(11). The inherited strictness and magnetic budget
are cited at the exact input above and are not claimed as new.

[source]: ../../b08_bv_longitudinal_20261130/haar/inputs/source_transfer_theorem.md
[gram]: ../../b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md
[longitudinal]: ../../b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
[conditional]: ../../b08_bv_conditional_20261130/conditional/complete_conditional_current_covariance.md
[bands]: ../../b08_bv_two_gap_20261129/bands/complete_actual_two_gap_bounds.md
