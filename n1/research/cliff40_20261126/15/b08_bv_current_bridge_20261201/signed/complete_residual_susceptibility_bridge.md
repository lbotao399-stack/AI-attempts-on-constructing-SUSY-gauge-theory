# The complete folded residual and the physical susceptibility bound

1 December 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/history_exchange`. Issue 149, task `cliff40-15`,
original Wilson–Majorana B08.3. Original-source input:
`890995fbbfb84c8b839ad648dcfa45799e28498f`. The physical susceptibility
and frequency inputs are the separate PR207 revision
`375d6163f41b28920b69e719b300b5aaa38eb3a5`.

The actual folded residual in the new numerator and determinant
certificates is bounded by two complete ordinary source readouts
at `t-1`. The upstream susceptibility theorem therefore bounds this
same residual absolutely. Its size relative to the original signed
margin remains unproved. This bridge claims no endpoint sign or score.

## 1. Exact comparison, retaining the two arcs

Keep the original family, now at its positive endpoint:
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad m=1/2592,
\qquad g_N^2=1/\log N,\quad\beta_N=4\log N.
\tag{1}
\]
All marks, the full thermal form, the complete transfer basis, and
\(E_{rs}=\log(\lambda_r/\lambda_s)>0\) retain their original meanings.
The exact result is
\[
\begin{aligned}
&\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\left\|\langle r|T_{\chi^E}-T_{\chi^B}|s\rangle
-\gamma_0\langle r|T_\chi|s\rangle\right\|^2\\
&\qquad\le
\langle\chi^E,\chi^E\rangle_{t-1}
+\operatorname{Re}\langle\chi^E,\gamma_0\chi^E\rangle_{t-1}
+\langle\chi^B,\chi^B\rangle_{t-1}
-\operatorname{Re}\langle\chi^B,\gamma_0\chi^B\rangle_{t-1}.
\end{aligned}
\tag{2}
\]
Every source in (2) is complete. In particular electric and magnetic
norm at a zero full-current transition is retained.

First, the full Clifford identity is
\[
\begin{aligned}
&\left\|\langle r|T_{\chi^E}-T_{\chi^B}|s\rangle
-\gamma_0\langle r|T_\chi|s\rangle\right\|^2\\
&=2\left[\|\langle r|T_{\chi^E}|s\rangle\|^2
-\langle r|T_{\chi^E}|s\rangle^\dagger\gamma_0
 \langle r|T_{\chi^E}|s\rangle\right]\\
&\quad+2\left[\|\langle r|T_{\chi^B}|s\rangle\|^2
+\langle r|T_{\chi^B}|s\rangle^\dagger\gamma_0
 \langle r|T_{\chi^B}|s\rangle\right].
\end{aligned}
\tag{3}
\]
Both full quadratic forms are nonnegative. Equation (3) is the exact
cross-term cancellation in the [numerator calculation][numerator];
it is not a restriction of either spinor column.

The positive electric combination on the right of (2) is exactly
\[
\begin{aligned}
&\frac1{N^3Z_N}\sum_p
\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\Bigg\{
\lambda_r^{N-t-1}\lambda_s^{t-3}
\left[\|\langle r|T_{\chi^E}|s\rangle\|^2
-\langle r|T_{\chi^E}|s\rangle^\dagger\gamma_0
 \langle r|T_{\chi^E}|s\rangle\right]\\
&\qquad+
\lambda_s^{N-t-1}\lambda_r^{t-3}
\left[\|\langle r|T_{\chi^E}|s\rangle\|^2
+\langle r|T_{\chi^E}|s\rangle^\dagger\gamma_0
 \langle r|T_{\chi^E}|s\rangle\right]\Bigg\}\\
&\quad+\frac1{N^3Z_N}\sum_p
\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r=\lambda_s}}
\lambda_r^{N-4}\|\langle r|T_{\chi^E}|s\rangle\|^2.
\end{aligned}
\tag{4}
\]
The positive magnetic combination on the right of (2) is exactly
\[
\begin{aligned}
&\frac1{N^3Z_N}\sum_p
\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\Bigg\{
\lambda_r^{N-t-1}\lambda_s^{t-3}
\left[\|\langle r|T_{\chi^B}|s\rangle\|^2
+\langle r|T_{\chi^B}|s\rangle^\dagger\gamma_0
 \langle r|T_{\chi^B}|s\rangle\right]\\
&\qquad+
\lambda_s^{N-t-1}\lambda_r^{t-3}
\left[\|\langle r|T_{\chi^B}|s\rangle\|^2
-\langle r|T_{\chi^B}|s\rangle^\dagger\gamma_0
 \langle r|T_{\chi^B}|s\rangle\right]\Bigg\}\\
&\quad+\frac1{N^3Z_N}\sum_p
\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r=\lambda_s}}
\lambda_r^{N-4}\|\langle r|T_{\chi^B}|s\rangle\|^2.
\end{aligned}
\tag{5}
\]
The equal-gap sums in (4)–(5) are over all ordered pairs. Their
gamma-zero contributions cancel by the original coherent adjoint;
their ordinary positive weights remain.

The scalar comparison needed for every positive-gap row is the exact
identity
\[
\begin{aligned}
&\lambda_r^{N-t-1}\lambda_s^{t-3}
-2\sinh E_{rs}
\left[\lambda_r^{N-t-2}\lambda_s^{t-2}
-\lambda_s^{N-t-2}\lambda_r^{t-2}\right]\\
&\qquad=
\lambda_r^{N-t-3}\lambda_s^{t-1}
+2\sinh E_{rs}\lambda_s^{N-t-2}\lambda_r^{t-2}>0.
\end{aligned}
\tag{6}
\]
The full derivative weight on the left of (2) equals
\(\sinh E_{rs}\) times the difference of the two original arc
weights, divided by \(N^3Z_N\). Multiply (6) by the electric and
magnetic quadratic forms in (3), then include the nonnegative reverse
arc and equal-gap terms in (4)–(5). This proves (2). The calculation
uses both original orientations; it changes no source or field law.
All sums are finite by the original complete source trace bounds.

## 2. The imported physical upper bound has the correct source orientation

In the upstream [critical-spin susceptibility theorem, equation (1)]
[susceptibility], the plus external-spin electric diagonal is one
half of the electric combination in (2), and the minus external-spin
magnetic diagonal is one half of its magnetic combination. This
dictionary is exactly (4)–(5): the original gamma-zero readout has
the minus sign on the forward arc. It requires no change of basis
or restriction of the complete spinor tensor in this calculation.

Use the upstream finite constant \(C_m\), enlarged once to cover both
of those original source diagonals. It is independent of `N` on the
stated running family; its numerical value is not supplied by the
upstream theorem. Applying that theorem at its admitted neighboring
time `t-1`, with its stated cutoff scope, gives the actual bound
\[
\begin{aligned}
&\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\left\|\langle r|T_{\chi^E}-T_{\chi^B}|s\rangle
-\gamma_0\langle r|T_\chi|s\rangle\right\|^2\\
&\qquad\le
\frac{4C_mg_N^2}{N}
\exp\!\left[-(t-1)\log\left(1+m+\frac1{4\beta_N}\right)\right].
\end{aligned}
\tag{7}
\]
This is an upper bound on the very same folded source norm as the
new signed certificates. It is not a bound on a substituted local
self-correlator. Its coherent adjoint still reverses the sign of
`gamma_0` on the opposite orientation, as in (14) of the numerator
note. All original clover leaves, density derivatives, electric
half-marks, two coherent orders and Ward contacts remain in the
sources to which the imported physical theorem applies.

## 3. Why the supplied lower bounds do not finish the sign criterion

The new numerator certificate would prove the positive endpoint sign
if the following actual comparison were established:
\[
\frac{4C_mg_N^2}{N}
\exp\!\left[-(t-1)\log\left(1+m+\frac1{4\beta_N}\right)\right]
<
\frac{[G_+^2-(\partial_0^cc_1)^2]^2}
{G_+[G_+^2+2c_2G_+/t-(\partial_0^cc_1)^2]}.
\tag{8}
\]
Equation (7) proves the required upper side; (8) remains unproved.
The [positive-endpoint frequency theorem][frequency] gives eventual
\(G_+>|\partial_0^cc_1|\) and, for the unchanged full current,
\[
\begin{aligned}
\lim_{\substack{N\to\infty\\3\mid N}}
\frac1N\log(c_2+c_1)
&=\lim_{\substack{N\to\infty\\3\mid N}}
\frac1N\log(c_2-c_1)
=-\frac13\log(1+m),\\
\lim_{\substack{N\to\infty\\3\mid N}}
\frac1N\log(G_+-\partial_0^cc_1)
&=\lim_{\substack{N\to\infty\\3\mid N}}
\frac1N\log(G_++\partial_0^cc_1)
=-\frac13\log(1+m).
\end{aligned}
\tag{9}
\]
Its full relative derivative limit gives the second line from the
first. Since
\(G_+^2-(\partial_0^cc_1)^2
=(G_+-\partial_0^cc_1)(G_++\partial_0^cc_1)\),
the same results imply
\[
\lim_{\substack{N\to\infty\\3\mid N}}
\frac1N\log
\frac{[G_+^2-(\partial_0^cc_1)^2]^2}
{G_+[G_+^2+2c_2G_+/t-(\partial_0^cc_1)^2]}
=-\frac13\log(1+m).
\tag{10}
\]
The left side of (8) has exactly the same logarithmic limit.
The additional exponent available in (7) is bounded explicitly by
\[
\frac{t-1}{4\beta_N(1+m)+1}
\le (t-1)\log\frac{1+m+1/(4\beta_N)}{1+m}
\le\frac{t-1}{4\beta_N(1+m)}.
\tag{11}
\]
Its lower bound is
\((N/3-1)/[16(1+m)\log N+1]\), which tends to infinity.
The limits (9)–(10) contain no bound on their error at the scale
in (11). The supplied lower band estimates hold for each fixed
positive energy width; no bound uniform at width `1/(4 beta_N)`
has been supplied. They therefore do not compare the two actual
sides of (8). Equal leading logarithmic rates alone do not imply
that comparison.

The determinant certificate has the same unresolved issue: the
absolute estimate (7) can be inserted in its exact remainder bound,
but no physical lower margin for its positive two-history kernel
at this scale follows. The remaining estimate is a current-relative
bound on the complete source norm, or a lower bound for the original
signed margins with an error controlled on the scale (11). The
original numerator, determinant, mass cap, time prescription and
score remain unchanged.

This is an analytic-only bridge. Its new calculation is the exact
scalar identity (6) and its multiplication by the full nonnegative
source quadratic forms. No additional executable scientific group
or new physical integration is claimed.

[numerator]: full_spinor_endpoint_margin.md
[susceptibility]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/critical_spin_susceptibility.md
[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
