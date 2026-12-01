# The explicit susceptibility budget cannot certify the new numerator margin

1 December 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/history_exchange`. The comparison was proposed
by `/root` and independently derived here. Issue 149, task `cliff40-15`,
original Wilson–Majorana B08.3. Original-source input:
`890995fbbfb84c8b839ad648dcfa45799e28498f`. Both upstream cap estimates
and their scope review are read at PR207
`375d6163f41b28920b69e719b300b5aaa38eb3a5`.

On an explicit cofinal sequence of admitted periods, the sufficient
threshold in the new numerator certificate divided by the explicit
susceptibility upper budget tends to zero. Thus inserting that upper
budget into the certificate cannot prove the positive endpoint sign
eventually on this sequence. This is a comparison of actual physical
bounds. It asserts no lower bound on the actual residual and no sign
of the actual numerator.

## 1. Exact upstream scope and full-current contraction

Fix the original positive endpoint and running family:
\[
m=1/2592,\qquad t=N/3,\qquad
g_N^2=1/\log N,\qquad\beta_N=4\log N.
\tag{1}
\]
Use only the compatible cubic tilings in
[the nonnegative-cap coefficient theorem, equation (3)][cap], as
retained by its [distinct scope review][scope]. This is not the
all-spatial-period assertion about the even–odd energy gap in equation
(1) of that theorem.

For an explicit infinite family take \(N=3\cdot2^j\), with integer
\(j\ge4\), and the upstream box length \(L\) equal to the first
power of two at least \(\sqrt{\beta_N}\). These are the refinements
listed in the [original compatible-cube Gram statement][tilings].
They obey
\[
\sqrt{\beta_N}\le L<2\sqrt{\beta_N},\qquad
4\log(3\cdot2^j)<4(j+2)\le4^{j-1},\qquad
L\le2^{j-1},\qquad N/L\in2\mathbb N.
\tag{2}
\]
The middle bound holds at `j=4` and persists by induction. Thus these
are admitted periods at least 48 and form a cofinal compatible
subsequence without altering the original coupling.

Choose the upstream parameter \(\epsilon=1/2\). Its coefficient at
this fixed mass is strictly greater than
\[
\frac{26057112}{10^7}
-\frac{31123}{3696\cdot2592}-\frac12
=\frac{1573567006153}{748440000000}
=1+\frac{825127006153}{748440000000}>1.
\tag{3}
\]
The imported finite constant \(C_{1/2}\) is the constant
\(C_\epsilon\) in that theorem at this choice; it is independent
of the cutoff. Evaluating each complete electric–magnetic form on
the full current `chi^E+chi^B`, and adding the two original forms,
gives
\[
c_2(t-1)
\le\frac{2C_{1/2}g_N^2}{N}(\beta_N+2592)
\exp\!\left[-(t-1)\log\left(1+m+\frac1{\beta_N}\right)\right].
\tag{4}
\]
The factor two is the sum of the two complete full-current forms.
In each, the full coefficient vector has electric and magnetic
entries both equal to one, so the diagonal upper form contributes
`beta_N` plus its original second diagonal. That second diagonal is
at most `1/m=2592`. Equation (3) also permits the displayed weaker
exponential coefficient `1/beta_N`. Both thermal orientations and
all internal common momenta remain in these ordinary current forms.
The full current is not replaced by an individual plane.

The exact centered-difference identity then gives
\[
\begin{aligned}
0<G_+
&=\frac{c_2(t-1)-c_2(t+1)}2
<\frac{c_2(t-1)}2\\
&\le\frac{C_{1/2}g_N^2}{N}(\beta_N+2592)
\exp\!\left[-(t-1)\log\left(1+m+\frac1{\beta_N}\right)\right].
\end{aligned}
\tag{5}
\]
The strict inequality uses the unchanged positive neighboring
ordinary current. No continuum time derivative is substituted.

## 2. The actual sufficient threshold is smaller than this current

The inherited positive-endpoint frequency theorem gives
\(G_+>|\partial_0^cc_1|\) eventually. At those same parameters the
threshold in [the numerator certificate, equation (12)][numerator]
satisfies the exact inequalities
\[
\begin{aligned}
0<&\frac{[G_+^2-(\partial_0^cc_1)^2]^2}
{G_+[G_+^2+2c_2G_+/t-(\partial_0^cc_1)^2]}\\
<&\frac{G_+^2-(\partial_0^cc_1)^2}{G_+}
\le G_+.
\end{aligned}
\tag{6}
\]
The first strict comparison retains the positive term `2 c2 G_+/t`
in its denominator. The original current and its gamma-zero
derivative are evaluated at the same mass and at `t=N/3` throughout.

The [susceptibility bridge, equation (7)][bridge] supplies the fixed
upper budget
\[
\frac{4C_mg_N^2}{N}
\exp\!\left[-(t-1)\log\left(1+m+\frac1{4\beta_N}\right)\right],
\tag{7}
\]
where \(C_m>0\) is its cutoff-independent upstream constant for
both complete source diagonals. The exact difference between the
two logarithmic decay coefficients obeys
\[
\log\frac{1+m+1/\beta_N}{1+m+1/(4\beta_N)}
=\log\left(1+\frac3{4\beta_N(1+m)+1}\right)
>\frac3{4\beta_N(1+m)+4}.
\tag{8}
\]
This is the strict inequality `log(1+x)>x/(1+x)` for positive `x`.
Combining (5)–(8), on the compatible subsequence and eventually under
the actual strict slope inequality, gives
\[
\begin{aligned}
0<&
\frac{
\displaystyle\frac{[G_+^2-(\partial_0^cc_1)^2]^2}
{G_+[G_+^2+2c_2G_+/t-(\partial_0^cc_1)^2]}}
{\displaystyle\frac{4C_mg_N^2}{N}
\exp[-(t-1)\log(1+m+1/(4\beta_N))]}\\
\le{}&\frac{C_{1/2}}{4C_m}(\beta_N+2592)
\exp\!\left[-\frac{3(t-1)}{4\beta_N(1+m)+4}\right]\\
={}&\frac{C_{1/2}}{4C_m}(4\log N+2592)
\exp\!\left[-\frac{N-3}{(2593/162)\log N+4}\right]
\longrightarrow0.
\end{aligned}
\tag{9}
\]
All constants in (9) are the imported fixed constants, and all
displayed rational coefficients are exact. The limit follows because
\[
\log(4\log N+2592)
-\frac{N-3}{(2593/162)\log N+4}\longrightarrow-\infty.
\tag{10}
\]
Consequently the explicit budget (7) eventually exceeds the exact
sufficient threshold (6) on this cofinal family. The strict budget
comparison in equation (8) of the susceptibility bridge therefore
fails there. No finite cutoff at which this starts is claimed,
because the upstream constants are not numerically specified.

## 3. Precise excluded inference

The result excludes the proposed substitution of the particular
absolute budget (7) into the new numerator sufficient condition.
It does not show that the actual source residual is larger than the
threshold. An upper bound on that residual supplies no such lower
bound. It also does not exclude a stronger absolute source estimate;
the cap theorem can itself be applied to the minority entries, and
any comparison of those estimates with the actual current needs
its own proof.

No physical endpoint sign, nonzero fitted determinant, admissible
mass sequence, or new completion credit follows. The compatible
subsequence is used only to disprove eventual success of this
particular all-period certification step. It does not restrict the
original acceptance family. All original sources, contacts,
Pfaffians, both arcs, and independent histories are unchanged.

This note is analytic-only. It adds no executable scientific group
and evaluates no physical or conditional Haar integral. Its distinct
review must retain the compatible-cube scope and the distinction
between the explicit upper budget and the actual residual norm.

[cap]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_cap_coefficient.md
[scope]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_cap_coefficient_scope.md
[tilings]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/massive_maxwell_decay.md
[numerator]: full_spinor_endpoint_margin.md
[bridge]: complete_residual_susceptibility_bridge.md
