# A one-sided endpoint margin in the complete original spinor

Human operator: Li Botao. Calculation: ChatGPT, GPT-6 Astra Pro,
`/root`. The strengthening in section 3 was contributed by
`/root/acceptance_audit`; independent whole-proof review is separate.
Input: `890995fbbfb84c8b839ad648dcfa45799e28498f`, Issue149, PR239.
This is a statement about the original Wilson–Majorana source, not a
new mass prescription. No physical endpoint sign is asserted without
the explicit residual inequality in section 4.

## 1. Original data and the full folded sum

Retain the original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad |m|\le1/2592,
\qquad g_N^2=1/\log N,\quad\beta_N=4\log N,
\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The original readouts have

\[
G_+=-\partial_0^c c_2>0,\qquad
\frac{P}{Z_N^2}=G_+\tau_2+(\partial_0^c c_1)\tau_1,
\qquad
\frac{\widehat\delta}{Z_N^2}=c_1\tau_2-c_2\tau_1.
\tag{2}
\]

Use the inherited complete transfer/translation basis. Its eigenvalues
are \(\lambda_r>0\), its spatial momenta are \(p_r\), and
\(E_{rs}=\log(\lambda_r/\lambda_s)>0\) when
\(\lambda_r>\lambda_s\). Each displayed sum over a pair of states
includes every spatial momentum with \(p_r=p_s\), every degeneracy,
and every full four-spinor matrix element. Folding pairs does not
remove the reversed thermal arc: its exact sum and difference give
the \(\cosh(tE_{rs}/2)\) and \(\sinh(tE_{rs}/2)\) below.
The original centered difference supplies \(\sinh E_{rs}\).

In particular,

\[
\begin{aligned}
G_+={}&\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2,\\
\partial_0^c c_1={}&\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\cosh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle.
\end{aligned}
\tag{3}
\]

The corresponding formulas for \(\tau_1,\tau_2\) replace the last
current column by the entire electric column, with the minus sign
for \(\tau_1\) in the first line. These are the original mixed rows,
with the physical signed vacuum normalization. The positive derivative
weight in (3) is used only to perform Cauchy–Schwarz on full spinors.
No spin component or momentum sector is removed.

## 2. Exact positive part of the physical numerator

In every full spinor matrix element the identity

\[
\begin{aligned}
2\langle r|T_{\chi^E}|s\rangle
={}&\langle r|T_\chi|s\rangle
 +\gamma_0\langle r|T_\chi|s\rangle\\
&+\bigl[\langle r|T_{\chi^E-\chi^B}|s\rangle
       -\gamma_0\langle r|T_\chi|s\rangle\bigr]
\end{aligned}
\tag{4}
\]

keeps \(T_\chi=T_{\chi^E}+T_{\chi^B}\) exactly. Substitute (4) in
(2). The term containing the first current column cancels as
\(G_+\partial_0^c c_1-(\partial_0^c c_1)G_+=0\).
The remaining exact identity is

\[
\begin{aligned}
\frac{2P}{Z_N^2}={}&
G_+\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\cosh(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2\\
&-(\partial_0^c c_1)
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle\\
&+\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\\
&\quad\cdot\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger
\bigl(G_+\coth(tE_{rs}/2)\gamma_0-\partial_0^c c_1\bigr)
\bigl(\langle r|T_{\chi^E-\chi^B}|s\rangle
       -\gamma_0\langle r|T_\chi|s\rangle\bigr)\right].
\end{aligned}
\tag{5}
\]

The first two lines of (5), taken together, equal the independent
double sum

\[
\begin{aligned}
&\sum_{\substack{r_1,s_1:\lambda_{r_1}>\lambda_{s_1}\\p_{r_1}=p_{s_1}}}
 \sum_{\substack{r_2,s_2:\lambda_{r_2}>\lambda_{s_2}\\p_{r_2}=p_{s_2}}}
\frac{4(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
        (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}}{N^6Z_N^2}
\sinh E_{r_1s_1}\sinh E_{r_2s_2}\\
&\quad\cdot\sinh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)\\
&\quad\cdot\left[
\|\langle r_1|T_\chi|s_1\rangle\|^2
\|\langle r_2|T_\chi|s_2\rangle\|^2
 -\bigl(\langle r_1|T_\chi|s_1\rangle^\dagger\gamma_0
        \langle r_1|T_\chi|s_1\rangle\bigr)
  \bigl(\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
        \langle r_2|T_\chi|s_2\rangle\bigr)\right]\ge0.
\end{aligned}
\tag{6}
\]

The inequality follows from \(\gamma_0^\dagger=\gamma_0\),
\(\gamma_0^2=I\), and
\( |u^\dagger\gamma_0u|\le\|u\|^2\) for a complete spinor.
The two histories and their momenta are independent. This is a
positive part of an exact decomposition on the actual interacting
law. It is not a claim that the last, signed line of (5) is positive.

## 3. A lower bound using only the full current readouts

Whenever \(G_+\ge|\partial_0^c c_1|\), the positive expression (6)
is at least

\[
\boxed{G_+^2-(\partial_0^c c_1)^2.}
\tag{7}
\]

Here is the complete scalar estimate without discarding any transition.
The absolute difference between the gamma-zero sum in (3)'s second
line and the gamma-zero sum in (5)'s second line is at most

\[
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\bigl[\cosh(tE_{rs}/2)-\sinh(tE_{rs}/2)\bigr]
\|\langle r|T_\chi|s\rangle\|^2.
\tag{8}
\]

Subtract \(G_+^2-(\partial_0^c c_1)^2\) from (6). The result is
bounded below by \(G_+-|\partial_0^c c_1|\) times (8), hence is
nonnegative. This proves (7). The hypothesis matters: a strict
full-current Wronskian alone does not imply (7)'s strict positivity.

At the actual fixed positive endpoint \(m=1/2592\), PR207's
[full source-plane derivative theorem][frequency], equation (2),
does imply

\[
-\partial_0^c(c_2+c_1)>0,\qquad
-\partial_0^c(c_2-c_1)>0,
\qquad G_+>|\partial_0^c c_1|
\tag{9}
\]

for every sufficiently large original period at each fixed positive
running constant. The implication evaluates the original full current
in both complete physical quadratic forms; it imposes no restriction
on the source in (5). Thus (6) is strictly positive at this endpoint
eventually. No all-mass-cap or finite-prefix version of (9) is asserted.

## 4. The full spinor residual and the actual sign criterion

The exact squared coefficient norm multiplying the residual in (5) is

\[
\begin{aligned}
&\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\left\|\bigl(G_+\coth(tE_{rs}/2)\gamma_0-
       \partial_0^c c_1\bigr)\langle r|T_\chi|s\rangle\right\|^2\\
&=G_+^2\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\coth^2(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2
-G_+(\partial_0^c c_1)^2\\
&\le G_+\left[G_+^2+\frac{2c_2G_+}{t}
                         -(\partial_0^c c_1)^2\right].
\end{aligned}
\tag{10}
\]

The last step is the inherited [complete thermal second-moment
bound][thermal]. Its scalar difference is
\(2\sinh E/\sinh(tE)\le2/t\); all equal-eigenvalue contributions
are retained in the physical \(c_2\) on the right. The complete
neighboring-time trace bounds make every displayed norm finite.

Combining (5), (7), (10) and one full-spinor Cauchy–Schwarz inequality
gives, whenever \(G_+\ge|\partial_0^c c_1|\),

\[
\boxed{\begin{aligned}
\frac{2P}{Z_N^2}\ge{}&G_+^2-(\partial_0^c c_1)^2\\
&-\left\{
G_+\left[G_+^2+\frac{2c_2G_+}{t}-(\partial_0^c c_1)^2\right]
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\right.\\
&\hspace{24mm}\left.\cdot
\left\|\langle r|T_{\chi^E-\chi^B}|s\rangle
       -\gamma_0\langle r|T_\chi|s\rangle\right\|^2
\right\}^{1/2}.
\end{aligned}}
\tag{11}
\]

Consequently, at an original mass satisfying the strict inequality
in (9), the following actual same-mass condition is sufficient for
\(P>0\):

\[
\boxed{\begin{aligned}
&\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\left\|\langle r|T_{\chi^E-\chi^B}|s\rangle
       -\gamma_0\langle r|T_\chi|s\rangle\right\|^2\\
&\quad<
\frac{[G_+^2-(\partial_0^c c_1)^2]^2}
 {G_+[G_+^2+2c_2G_+/t-(\partial_0^c c_1)^2]}.
\end{aligned}}
\tag{12}
\]

Replacing the minus sign before \(\gamma_0\) inside this full norm
by a plus sign yields the corresponding sufficient condition for
\(P<0\), under the same current-slope hypothesis. Indeed use
\(2\chi^E=\chi-\gamma_0\chi+
(\chi^E-\chi^B+\gamma_0\chi)\) in (2). The nonnegative double sum
(6) then appears with the opposite sign. This is an implication at
any mass where its hypotheses hold, not an assertion of (9) at the
negative endpoint.

The residual norm in (10)–(12) is exactly the full folded-transition
square displayed there. Its electric–magnetic cross terms cancel
exactly inside each complete spinor norm:

\[
\begin{aligned}
&\left\|\langle r|T_{\chi^E-\chi^B}|s\rangle
       -\gamma_0\langle r|T_\chi|s\rangle\right\|^2\\
&=2\|\langle r|T_{\chi^E}|s\rangle\|^2
 +2\|\langle r|T_{\chi^B}|s\rangle\|^2\\
&\quad-2\langle r|T_{\chi^E}|s\rangle^\dagger\gamma_0
                 \langle r|T_{\chi^E}|s\rangle
 +2\langle r|T_{\chi^B}|s\rangle^\dagger\gamma_0
                 \langle r|T_{\chi^B}|s\rangle.
\end{aligned}
\tag{13}
\]

This uses only \(\gamma_0^\dagger=\gamma_0\) and
\(\gamma_0^2=I\). Every electric and magnetic output remains.
The cancellation and the following adjoint check were contributed by
`/root/acceptance_audit` and are included in the distinct proof review.
Multiplication by \(\gamma_0\) changes the
coherent adjunction rule. In particular the reversed transition obeys

\[
\begin{aligned}
&\left\|\langle s|T_{\chi^E-\chi^B}|r\rangle
       -\gamma_0\langle s|T_\chi|r\rangle\right\|^2\\
&\qquad=\left\|\langle r|T_{\chi^E-\chi^B}|s\rangle
       +\gamma_0\langle r|T_\chi|s\rangle\right\|^2.
\end{aligned}
\tag{14}
\]

This follows from the original unitary coherent adjoint
\((-C\gamma_0)_{ab}\) and its sign under multiplication by
\(\gamma_0\). Thus the two orientations carry the two displayed
residuals, not two copies of the same local mark. The norm must not be relabeled as the
centered derivative of one unmodified local selfcorrelator. No
physical mark, source normalizer, or Ward readout is changed.

## 5. What has and has not been supplied

The old complete Gram theorem bounded \(|P|\). The new statements
(5)–(12) give an explicit nonnegative part and a **one-sided**
signed remainder bound in the complete original spinor. The positive
part is strictly positive at the actual positive endpoint eventually,
by the separately cited physical slope theorem. The norm threshold
(12) remains unproved on that actual family.

The critical-spin susceptibility in PR207 bounds the minority source
absolutely at the shifted exponential rate. It does not bound the
left side of (12) by the right side. The two sides cannot be compared
by replacing their long-distance factors with the common limiting
logarithmic rate: an exponent error of size \(1/\beta_N\) accumulates
over \(t=N/3\). The previous absolute magnetic estimate has the same
normalization limitation. The original coupling and finite-prefix
requirements of the endpoint supplier remain.

The original admissible alternative still requires actual masses with
\(\widehat\delta_N\ne0\) and
\(N|P_N/\widehat\delta_N|\to0\). Neither that sequence nor a full
endpoint supplier is constructed here. The reviewed Wilson value
remains \(1011/25=40.44\); no scoring file is changed.

[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
[thermal]: ../../b08_bv_exchange_20261201/conditional/complete_thermal_gram_remainder.md
