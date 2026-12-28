# The improved magnetic budget at the original physical mass scale

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Input: `baf072ab38acceeb214ef348394e2009379d7f3e`, PR #239.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.

## 1. Complete physical budget and its first strict improvement

Keep the original family and every source term declared in
[the work packet](../WORK_PACKET.md). The companion thermal calculation
proves, after the complete physical trace,

\[
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{\min\{156,4992/\beta_N\}}{25(1+m)t}
=\frac{3\min\{156,1248/\log N\}}{25(1+m)N}.
\tag{1}
\]

The new term is strictly smaller than the previously proved term
exactly when

\[
\log N>8.
\tag{2}
\]

For completeness, the positive exponential series with terms through
degree 80 and its geometric upper tail give

\[
2980<
\sum_{j=0}^{80}\frac{8^j}{j!}
< e^8
<\sum_{j=0}^{80}\frac{8^j}{j!}
 +\frac{8^{81}}{81!}\frac{1}{1-8/82}
<2981.
\tag{3}
\]

Each consecutive tail ratio is at most \(8/82<1\),
which proves the upper bound without a numerical approximation.
Consequently the first admitted cutoff at which the new term wins is
\(N=2982\). For every admitted \(N\ge2982\), the whole signed cap obeys

\[
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{3744}{25(1+m)N\log N}
\le\frac{9704448}{64775N\log N}.
\tag{4}
\]

The final denominator uses the exact original minimum
\(1+m\ge2591/2592\). No positive-mass assumption is used in (1)–(4).

## 2. What it gives for the same original determinant

Use the inherited original readouts
\(G_+=-\partial_0^c c_2>0\),
\(W=c_1\partial_0^c c_1+c_2G_+>0\), and
\(\widehat\delta=Z_N^2\delta\).
The [complete determinant calculation][certificate] gives

\[
\begin{aligned}
\left|\frac{\widehat\delta}{Z_N^2}-W\right|^2
\le{}&
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right]\\
<{}&\frac{3\min\{156,1248/\log N\}}{25(1+m)N}
\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right].
\end{aligned}
\tag{5}
\]

The strict second inequality is legitimate: the last bracket is
strictly positive. Indeed the complete two-column Gram and its exact
identity imply

\[
\begin{aligned}
&G_+\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right]-W^2\\
&\qquad=c_1^2\left[G_+^2+\frac{2c_2G_+}{t}
                         -(\partial_0^c c_1)^2\right]\ge0,
\qquad W>0.
\end{aligned}
\tag{6}
\]

The new budget therefore strengthens a valid physical determinant
enclosure. It is not itself a determinant lower margin.

## 3. A definite limitation at the actual positive endpoint

This subsection concerns only the fixed original endpoint
\(m=1/2592\). The actual frequency theorem in PR #207 at
`2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6` applies to every full
electric/magnetic source combination. Adding its two complete
temporal contributions gives, for the original whole current,

\[
\begin{aligned}
\lim_{N\to\infty}\frac1N\log c_2(N/3)
 &=-\frac13\log\frac{2593}{2592},\\
\lim_{N\to\infty}\frac{G_+}{c_2}
 &=\sinh\!\left(\log\frac{2593}{2592}\right)
   =\frac{5185}{13442112},\\
\lim_{N\to\infty}\frac1N\log G_+
 &=-\frac13\log\frac{2593}{2592}<0.
\end{aligned}
\tag{7}
\]

These limits import the [actual interacting frequency theorem][frequency],
not a free-field approximation. The second equality also follows
directly from its original neighboring-time limits and
\(G_+=[c_2(t-1)-c_2(t+1)]/2\).
Both thermal contributions remain in each original readout.

For every \(N\ge2982\), the explicit budget substituted into (5)
at this endpoint is exactly

\[
\frac{9704448}{64825N\log N}.
\tag{8}
\]

Its logarithm divided by \(N\) tends to zero. Equation (7) consequently
proves the actual relative statement

\[
\lim_{N\to\infty}
\frac{64825N\log N}{9704448}\,G_+=0.
\tag{9}
\]

Combining (6) and (9), for all sufficiently large admitted cutoffs at
this fixed endpoint,

\[
\boxed{\begin{aligned}
W^2
&<\frac{9704448}{64825N\log N}
\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right].
\end{aligned}}
\tag{10}
\]

Thus the sufficient positivity test obtained by substituting this
absolute magnetic budget into the previous mass certificate fails
eventually at the actual fixed positive endpoint. This is a conclusion
about that sufficient test. It does not give the sign of the actual
determinant or numerator, and does not rule out the test using the
actual magnetic norm in place of its absolute upper bound. It also
does not rule out a residual construction using selected masses.

## 4. Remaining accepted output

The [original condition][condition] still requires actual admitted
masses with

\[
\widehat\delta_N(m_N)\ne0,\qquad
N\left|P_N(m_N)/\widehat\delta_N(m_N)\right|\longrightarrow0.
\tag{11}
\]

The full-source tilted Wilson identity in the companion note supplies
an absolute spinor estimate with every curvature-row commutator
retained. Those terms still need an estimate in the original separated
current norm. Vacuum plaquette bounds and (7) do not furnish it.
No endpoint sign, admissible residual sequence or new score is claimed.

`verify_actual_margin_scope.py` checks (2)–(4), (6) and the rational
constant in (7) in exact arithmetic. It does not check a physical Haar
integral or the all-cutoff imported theorem. The analytic implication
(7)–(10) is proved here. All source products in (5) and (11) retain
their independent histories and original powers of \(Z_N\).

[certificate]: ../../b08_bv_exchange_20261201/residual/complete_same_mass_ratio_certificate.md
[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
