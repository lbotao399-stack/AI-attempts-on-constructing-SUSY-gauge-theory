# Midpoint control of the complete thermal source terms

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root.
The weighted mixed-row Cauchy–Schwarz sharpening was contributed by
/root/relative_source. Independent whole-calculation review is separate.
Issue 149, task cliff40-15, original Wilson–Majorana B08.3.
Original input: a0d2b249f0bc2a78b6a6118509a11c04936bf430.
Imported positive-endpoint theorem: PR207 at
375d6163f41b28920b69e719b300b5aaa38eb3a5.

**Result.** The complete thermal second-moment excess is bounded by the
actual ordinary current at the midpoint. At the fixed positive endpoint
it has relative exponential rate at most \(-\log(2593/2592)/6\).
The complete mixed electric row and both original Ward products admit
the same rate after the exact rearrangement below. The remaining full
signed electric–current contraction is not assigned a sign.

## 1. Original sources and time prescription

Keep the original family and readouts:
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,\qquad
g_N^2=1/\log N,\quad\beta_N=4\log N,
\]
\[
G_+=-\partial_0^c c_2(t)>0,\qquad
\frac{P}{Z_N^2}=G_+\tau_2+(\partial_0^c c_1)\tau_1,\qquad
\frac{\widehat\delta}{Z_N^2}=c_1\tau_2-c_2\tau_1.
\tag{1}
\]

The complete marks \(T_\chi,T_{\chi^E},T_{\chi^B}\), positive transfer
eigenvalues \(\lambda_r\), spatial momenta \(p_r\), and
\(E_{rs}=\log(\lambda_r/\lambda_s)>0\) for \(\lambda_r>\lambda_s\)
have their inherited meanings in the [thermal theorem][thermal].
Every norm and contraction includes all four spinor outputs. Every sum
retains all common momenta and all multiplicities.

At each integer disjoint separation \(u\), the ordinary current is
\[
\begin{aligned}
c_2(u)={}&
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\cosh\!\left(\frac{N-2u}{2}E_{rs}\right)
\|\langle r|T_\chi|s\rangle\|^2\\
&+\sum_{\substack{r,s:\lambda_r=\lambda_s\\p_r=p_s}}
\frac{\lambda_r^{N-4}}{N^3Z_N}
\|\langle r|T_\chi|s\rangle\|^2 .
\end{aligned}
\tag{2}
\]
The equal-gap sum is over all ordered pairs. Its centered derivative
vanishes, while its ordinary weight stays in every current bound.
The same formula with the entire electric mark gives
\(\langle\chi^E,\chi^E\rangle_u\).
The midpoint is an auxiliary physical readout used to estimate the
unchanged target \(t=N/3\).

## 2. Sharp midpoint bound for the complete second moment

The exact identity and strict inequality are
\[
\begin{aligned}
0<&
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
[\coth^2(tE_{rs}/2)-1]
\|\langle r|T_\chi|s\rangle\|^2\\
={}&
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2\\
<&\frac2t\,c_2(\lfloor N/2\rfloor).
\end{aligned}
\tag{3}
\]
For each positive gap,
\[
0<\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}<\frac2t,\qquad
\cosh\!\left[\left(\frac N2-\lfloor N/2\rfloor\right)E_{rs}\right]\ge1.
\tag{4}
\]
Indeed \(\sinh E_{rs}/E_{rs}\) is strictly increasing: the numerator
of its derivative is \(E_{rs}\cosh E_{rs}-\sinh E_{rs}\), which starts
at zero and has positive derivative \(E_{rs}\sinh E_{rs}\).
Here \(t/2>1\), including odd \(t\).
The second factor in (4) is one for even \(N\) and
\(\cosh(E_{rs}/2)\) for odd \(N\). Equation (2) proves (3) at both
parities. Strictness follows from \(G_+>0\).
The scalar constant \(2/t\) is sharp: the weight ratio to the midpoint
cosh tends to \(2/t\) when the positive gap decreases to zero.

The inherited neighboring-time trace bounds make all norms finite.
Positive partial sums pass to the full trace by monotone convergence.
At exactly zero gap no value of \(\coth\) is assigned; its original
derivative contribution is zero.

## 3. First moments and their exact parity-dependent constants

The complete first-moment excess is
\[
\begin{aligned}
0<&
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
[\coth(tE_{rs}/2)-1]\|\langle r|T_\chi|s\rangle\|^2\\
={}&
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}e^{-tE_{rs}/2}\|\langle r|T_\chi|s\rangle\|^2
<\frac{c_2(\lfloor N/2\rfloor)}t.
\end{aligned}
\tag{5}
\]
This follows from
\(\coth(tE_{rs}/2)-1\le[\coth^2(tE_{rs}/2)-1]/2\).
More precisely, its ratio to the full midpoint current is at most
\[
\begin{cases}
\displaystyle\frac2{t+2}
 \left(\frac{t-2}{t+2}\right)^{(t-2)/4},&N\text{ even},\\[2mm]
\displaystyle\frac2{t+1}
 \left(\frac{t-1}{t+1}\right)^{(t-1)/2},&N\text{ odd}.
\end{cases}
\tag{6}
\]
These are the exact maxima of the complete scalar weight ratios.
For even \(N\), the ratio is
\(\sinh E_{rs}\exp(-tE_{rs}/2)\). Its unique maximum is at
\[
E_{rs}=\frac12\log\frac{t+2}{t-2}.
\tag{7}
\]
Its derivative is positive before (7) and negative afterwards.
For odd \(N\), retaining the midpoint cosh gives exactly
\[
\frac{\sinh E_{rs}e^{-tE_{rs}/2}}{\cosh(E_{rs}/2)}
=e^{-(t-1)E_{rs}/2}-e^{-(t+1)E_{rs}/2},
\tag{8}
\]
whose unique maximum occurs at
\(E_{rs}=\log[(t+1)/(t-1)]\). Substitution gives (6).
Both ratios vanish at zero and infinite gap, so their maxima are
global. Both constants are strictly below \(1/t\), since
\[
\sinh E_{rs}e^{-tE_{rs}/2}
=\frac{\sinh E_{rs}}{2\sinh(tE_{rs}/2)}
 (1-e^{-tE_{rs}})<\frac1t.
\tag{9}
\]
The odd midpoint denominator only decreases this ratio.
Equal-gap ordinary contributions can only decrease the full-source
ratio. These statements also apply to the complete electric or magnetic
mark, with non-strict inequalities if its positive-gap norm vanishes.

The original gamma-zero readout therefore satisfies
\[
\begin{aligned}
\left|\partial_0^c c_1-
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle\right|
<\frac{c_2(\lfloor N/2\rfloor)}t .
\end{aligned}
\tag{10}
\]
Only the complete-spinor inequality
\(|u^\dagger\gamma_0u|\le\|u\|^2\) is used.

## 4. Complete mixed electric row

Cauchy–Schwarz with the nonnegative weight in (5), applied to the
complete current and electric columns, gives
\[
\begin{aligned}
&\left|\tau_2-
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_{\chi^E}|s\rangle\right]\right|\\
&\qquad\le\frac1t
\sqrt{c_2(\lfloor N/2\rfloor)
 \langle\chi^E,\chi^E\rangle_{\lfloor N/2\rfloor}} .
\end{aligned}
\tag{11}
\]
Both factors are full ordinary physical source norms. Electric norm at
zero full current remains. The sharper common constant (6) can replace
\(1/t\) in (10)–(11), since it bounds both first moments before
Cauchy–Schwarz.

This does not identify the two coherent orientations of a
gamma-multiplied local mark. The original adjoint rule still changes
that sign on reversal. Equation (11) compares a complete folded sum
with its exact correction; it defines no replacement local current.

## 5. Both original independent-history products

Keep the original \(\tau_1\) exactly. Equations (1), (10), (11) give
\[
\begin{aligned}
&\left|\frac P{Z_N^2}
-G_+\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_{\chi^E}|s\rangle\right]\right.\\
&\left.\quad-\tau_1
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle\right|\\
&\quad\le\frac{G_+}t
\sqrt{c_2(\lfloor N/2\rfloor)
 \langle\chi^E,\chi^E\rangle_{\lfloor N/2\rfloor}}
+\frac{|\tau_1|}t c_2(\lfloor N/2\rfloor),
\end{aligned}
\tag{12}
\]
\[
\begin{aligned}
&\left|\frac{\widehat\delta}{Z_N^2}
-c_1\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\operatorname{Re}\!\left[
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_{\chi^E}|s\rangle\right]+c_2\tau_1\right|\\
&\quad\le\frac{|c_1|}t
\sqrt{c_2(\lfloor N/2\rfloor)
 \langle\chi^E,\chi^E\rangle_{\lfloor N/2\rfloor}}.
\end{aligned}
\tag{13}
\]
Every product retains its two separately integrated histories.
Expanding it does not identify their transition pairs or momenta.
The exact thermal correction is retained in the error bound; neither
physical arc, source, Pfaffian coefficient, nor contact is removed.

## 6. Relative exponential rate at the actual positive endpoint

Set \(m=1/2592\). The [positive-endpoint frequency theorem][frequency],
equations (1)–(3), gives
\[
\lim_{\substack{N\to\infty\\3\mid N}}c_2(t)^{1/N}
=\lim_{\substack{N\to\infty\\3\mid N}}G_+^{1/N}
=\left(\frac{2592}{2593}\right)^{1/3},
\tag{14}
\]
\[
\lim_{\substack{N\to\infty\\3\mid N}}
[G_+^2-(\partial_0^c c_1)^2]^{1/N}
=\left(\frac{2592}{2593}\right)^{2/3}.
\tag{15}
\]
For (15), the theorem makes
\(-\partial_0^c(c_2+c_1)\) and \(-\partial_0^c(c_2-c_1)\) positive
eventually, each with the rate in (14). Their product is exactly the
quantity in (15). No subtraction of limiting rates is used.

The all-field massive inverse estimate in that same source, applied
at the integer midpoint to each complete mark, gives
\[
\begin{aligned}
\limsup_{\substack{N\to\infty\\3\mid N}}
 c_2(\lfloor N/2\rfloor)^{1/N}
&\le\left(\frac{2592}{2593}\right)^{1/2},\\
\limsup_{\substack{N\to\infty\\3\mid N}}
 \langle\chi^E,\chi^E\rangle_{\lfloor N/2\rfloor}^{1/N}
&\le\left(\frac{2592}{2593}\right)^{1/2}.
\end{aligned}
\tag{16}
\]
Use its inverse estimate at any fixed positive rate below
\(\log(2593/2592)\), take the cutoff limit, then increase that rate
to \(\log(2593/2592)\). In the spatially averaged/summed representation,
the product of the complete source and sink row norms is bounded
independently of the cutoff; the Pfaffian is positive at this mass. This requires
no frequency statement at a fractional time. The same neighboring-time
bound on the complete mixed row yields
\[
\limsup_{\substack{N\to\infty\\3\mid N}}
\left(\frac{|\tau_1|}{c_2(t)}\right)^{1/N}\le1.
\tag{17}
\]
Here centered differentiation is exactly the half-difference of the
two complete mixed correlators at \(t+1\) and \(t-1\). The same
all-field inverse estimate applies to each, and the one-step shifts
do not change its \(N\)th-root bound.

The \(N\)th root of the complete excess in (3) divided by \(G_+\)
therefore has limit superior at most \((2592/2593)^{1/6}\).
The same is true after multiplying that excess by
\(G_+/[G_+^2-(\partial_0^cc_1)^2]\). An explicit finite upper
quantity for the latter is
\[
\boxed{
\limsup_{\substack{N\to\infty\\3\mid N}}
\left[
\frac{2G_+c_2(\lfloor N/2\rfloor)}
 {t[G_+^2-(\partial_0^cc_1)^2]}
\right]^{1/N}
\le\left(\frac{2592}{2593}\right)^{1/6}<1.}
\tag{18}
\]
The \(N\)th root of the absolute error in (11) divided by \(G_+\)
also has that upper limit, by (14), (16).
Finally, dividing either complete product error in (12)–(13) by
\(c_2(t)^2\) gives the same \(N\)th-root upper limit, by
(14), (16), (17) and \(|c_1|\le c_2\). For undivided products the
denominator is precisely the original \((Z_Nc_2(t))^2\).
These statements include zero errors without a logarithm convention.

Every admitted even and odd period is covered eventually. No
compatible-cube subsequence is required. The finite inequalities
(3)–(13) hold on the stated signed cap; the rate assertions are
restricted to the fixed positive endpoint.

## 7. Acceptance boundary

This is relative control of the exact thermal terms, sharper than
the earlier \(2c_2(t)/t\) bound. The companion joint calculation uses
(18) for the whole coefficient Gram form and the full sufficient
threshold. The surviving signed electric–current contractions in
(12)–(13) are not evaluated or bounded with the needed sign.
Exponential precision in actual-current units does not prove a
nonzero signed limit. No endpoint supplier or admissible small-ratio
mass sequence is constructed; new completion credit is zero.

The finite verifier checks exact scalar identities and complete
four-spinor contractions at both parities. Its spectra are algebra
fixtures, not physical eigenvalues or evaluated Haar integrals.
The analytic proof supplies the uniform inequalities and imports
the physical rate theorem at its pinned scope.

[thermal]: ../../b08_bv_exchange_20261201/conditional/complete_thermal_gram_remainder.md
[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md

