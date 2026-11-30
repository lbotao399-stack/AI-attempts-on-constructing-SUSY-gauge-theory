# Conditional covariance at the complete physical current scale

30 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/conditional_gap`.
Input: PR #239, `68306a29bb3d471f80a9a26ea6eef71748582087`,
tree `861cfa68c2399b576c5045c969661a8b6559d950`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.

**Result.** Equations (6)–(7) separate the complete signed numerator
into between-gap covariance and the retained two-parity conditional
source covariance. Equation (11) bounds the latter at the actual
current scale by two complete Gram deficits. Its current second
moment is exactly a combination of the original three thermal
separations, not an assumed spectral-gap estimate. Its electric factor
retains every electric contribution at a zero of the full-current
matrix element. No physical value of those factors or signed means
is certified. Endpoint signs, determinant exclusion and the original
small-ratio sequence remain open; reviewed `1011/25=40.44` and the
ledger remain unchanged.

## 1. Full original sources and the measure that is disintegrated

The family is exactly
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad g_N^2=1/\log N,\quad\beta_N=4\log N,
\quad J=\lceil64\log N\rceil-2.
\tag{1}
\]
All formulas are at one fixed admitted mass and these same parameters.
The [complete source theorem][source], [ordered density theorem][density]
and [original current identity][ward] give the original full operators
\[
\begin{aligned}
F_m^{\mathrm{can}}
&=e^{-c^TA_{\mathrm{can}}c/2}\det B_m\,\Gamma(B_m^{-1})
 e^{-c^\dagger A_{\mathrm{can}}^\dagger(c^\dagger)^T/2},\\
B_m&=(m+4)I-\tfrac12\sum_{i=1}^3(T_i+T_i^\dagger),\qquad
A_{\mathrm{can}}=\tfrac i2\sum_{i=1}^3
 (\epsilon\sigma_i)(T_i-T_i^\dagger),\\
F_m^{\mathrm{can}}[
\psi_{i_1}\cdots\psi_{i_r}\bar\psi_{j_1}\cdots\bar\psi_{j_s}]
&=c_{i_1}\cdots c_{i_r}F_m^{\mathrm{can}}
 c_{j_1}^\dagger\cdots c_{j_s}^\dagger,\\
T&=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2},\\
T_{\chi^E_a}
&=T\left[\frac1{\beta_N}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
(F_m^{\mathrm{can}})^{-1/2}
\{D_i^j,F_m^{\mathrm{can}}[\lambda_b^j(x)]\}
(F_m^{\mathrm{can}})^{-1/2}\right]T,\\
T_{\chi^B_a}
&=T\left[(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}\!\left[\sum_x\chi^B(x)\right]_a
(F_m^{\mathrm{can}})^{-1/2}\right]T,\qquad
T_\chi=T_{\chi^E}+T_{\chi^B},\\
D_i^j&=L^j_{(x,i)}+R^j_{(x-e_i,i)}.
\end{aligned}
\tag{2}
\]
Each source monomial retains the Grassmann sign needed to put its
\(\psi\)'s before its \(\bar\psi\)'s, with each list otherwise
in the original order. This map retains every occupation and every
source coefficient; coincident products are mapped together. Both
terms of the electric anticommutator, their mixed products, both
surviving ordered transfer commutators and all density, Wilson and
cubic source contacts remain inside (2). The complete Pfaffian
polynomial on a singular chart is never replaced by division by its
vacuum coefficient.

Use the complete transfer/spatial-parity basis proved in the
[pinned parity theorem][parity]. It contains every state in every
momentum orbit \(\{p,-p\}\); it does not assign spatial parity
to a single generic momentum. For each nonzero current transition,
the full current and electric spinors have the same \(\gamma_0\)
eigenvalue, \(+1\) or \(-1\). Both values remain. The two
histories use independent complete copies of this basis.

For unequal eigenvalues retain the original ordering
\(\lambda_r>\lambda_s>0\) and gap
\(E_{rs}=\log(\lambda_r/\lambda_s)>0\). At equal eigenvalues
put \(E_{rs}=0\), retaining every **ordered** pair. The actual
full-current probability weights are
\[
\begin{cases}
\displaystyle
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}\cosh(tE_{rs}/2)
 \|\langle r|T_\chi|s\rangle\|^2}{N^3Z_Nc_2(t)},
 &\lambda_r>\lambda_s,\\[6pt]
\displaystyle
\frac{\lambda_r^{N-4}\|\langle r|T_\chi|s\rangle\|^2}
 {N^3Z_Nc_2(t)},&\lambda_r=\lambda_s.
\end{cases}
\tag{3}
\]
Their sum is exactly one by the [full-current spectral theorem][wronskian].
The first line includes both original arc weights
\(\lambda_r^{N-t-2}\lambda_s^{t-2}\) and
\(\lambda_s^{N-t-2}\lambda_r^{t-2}\); the second includes all
degeneracies. The global denominator is the original positive
\(c_2(t)\), including its equal-eigenvalue contribution.

In the following, \(\operatorname{mean}_{c_2}\) means the complete
weighted sum (3). Conditional mean and conditional probability mean
restriction of that sum to the indicated gap and parity value,
followed by division by that fiber's actual current weight. A fiber
of weight zero contributes zero. Covariance means mean of the product
minus product of the means, with the displayed law or conditional
law. Variance means mean of the square minus square of the mean.
These are operations on the original spectral sum, not new sources.
Ratios at a zero current matrix element may be assigned zero inside
these operations; the unnormalized mixed contractions there vanish.
The complete electric Gram below still includes electric-only matrix
elements at all such transitions.

## 2. Nonsingular complete rows before conditioning

The inherited quantities are
\(G_+=-\partial_0^cc_2>0\),
\(A=-\partial_0^c\langle\chi^E,\chi^E\rangle_t\) and
\(C=-\partial_0^c\operatorname{Re}\langle\chi^E,\chi^B\rangle_t\).
The four exact rows of [the pinned longitudinal proof][spectral] become
\[
\begin{aligned}
\frac{G_+}{c_2}
&=\operatorname{mean}_{c_2}
 [\sinh E_{rs}\tanh(tE_{rs}/2)],\\
\frac{\partial_0^cc_1}{c_2}
&=\operatorname{mean}_{c_2}\!\left[
\sinh E_{rs}
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2}
\right],\\
\frac{A+C}{c_2}=-\frac{\tau_1}{c_2}
&=\operatorname{mean}_{c_2}\!\left[
\sinh E_{rs}\tanh(tE_{rs}/2)
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}\right],\\
\frac{\tau_2}{c_2}
&=\operatorname{mean}_{c_2}\!\left[
\sinh E_{rs}
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2}
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}\right].
\end{aligned}
\tag{4}
\]
Multiplication of (3) by (4) recovers the complete nondivided source
contractions. Thus no transition-norm division defines a new physical
amplitude. Both derivative multipliers vanish exactly at zero gap.
There is no \(\coth\) in (4).

In particular,
\[
\frac{P}{(Z_Nc_2)^2}
=\frac{G_+}{c_2}\frac{\tau_2}{c_2}
 -\frac{\partial_0^cc_1}{c_2}\frac{A+C}{c_2}.
\tag{5}
\]
The products in (5) are two independent complete histories. The
source integrability used here follows from the original neighboring
thermal traces and complete-source Cauchy–Schwarz, not from a bound
on an inverse of a one-slice kernel.

## 3. Gap disintegration and the retained parity/source covariance

Condition first on the full gap \(E_{rs}\), retaining both parity
classes in that fiber. Expansion of the mean of the product in the
last row of (4) gives the exact identity
\[
\begin{aligned}
\frac{P}{(Z_Nc_2)^2}
={}&\frac{G_+}{c_2}
\operatorname{Cov}_{c_2}\!\left(
\sinh E_{rs}\operatorname{mean}_{c_2}\!\left[
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right],\,
\operatorname{mean}_{c_2}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right]\right)\\
&-\frac{\partial_0^cc_1}{c_2}
\operatorname{Cov}_{c_2}\!\left(
\sinh E_{rs}\tanh(tE_{rs}/2),\,
\operatorname{mean}_{c_2}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right]\right)\\
&+\frac{G_+}{c_2}\operatorname{mean}_{c_2}\!\left[
\sinh E_{rs}\operatorname{Cov}_{c_2}\!\left(
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2},\,
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right)\right].
\end{aligned}
\tag{6}
\]
The first two terms are between-gap covariance. Their product-of-means
terms cancel each other exactly, leaving the two independent products
in (5). The last term is the conditional source covariance. This
derivation is valid with all zero-gap current weight present.

In (7), \(\Pr_{c_2}(+1\mid E_{rs})\) and
\(\Pr_{c_2}(-1\mid E_{rs})\) are the actual probabilities that
the full gamma-zero ratio in (4) has the indicated value, conditional
on the gap. A conditional mean with the additional label \(+1\)
or \(-1\) uses that complete class. Direct multiplication gives
\[
\begin{aligned}
&\operatorname{Cov}_{c_2}\!\left(
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2},\,
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right)\\
&=2\Pr_{c_2}(+1\mid E_{rs})\Pr_{c_2}(-1\mid E_{rs})\\
&\quad\times\left\{
\operatorname{mean}_{c_2}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs},+1\right]
-\operatorname{mean}_{c_2}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs},-1\right]\right\}.
\end{aligned}
\tag{7}
\]
For example, the \(+1\) probability is the sum of the first
line of (3) in that entire positive-gap class divided by the sum
of that line in the entire gap fiber; its electric mean is the
same sum with \(\|\langle r|T_\chi|s\rangle\|^2\) replaced
by \(\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
\langle r|T_{\chi^E}|s\rangle]\), divided by its complete
class current sum. At zero gap use the second line of (3).
Thus (7) compares complete integrated source contractions, not
individual matrix-element ordering.

Conditioning further on both gap and parity makes the first
argument constant. Its conditional covariance is then zero by
measurability. The covariance between the two conditional means
is exactly (7); it remains in (6). No bound is obtained from the
zero within a single gap-and-parity fiber. Spatial parity does
not set the difference of electric means in (7) to zero or sign it.

## 4. A complete relative Gram bound for the conditional contribution

The original thermal form is
\[
\langle\chi^E,\chi^E\rangle_t
=\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\mathrm{physical}}
 [T^{N-t-2}(T_{\chi^E_a})^\dagger T^{t-2}T_{\chi^E_a}].
\tag{8}
\]
Its spectral sum uses the coefficients in (3) with the full-current
norm replaced by the complete electric norm. This includes every
electric-only transition with zero full-current norm and both
electric boundary legs and all their mixed terms.

The complete spinor Cauchy–Schwarz inequality proves
\[
\begin{aligned}
&\operatorname{mean}_{c_2}\!\left[
\left(\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}\right)^2\right]
\le\frac{\langle\chi^E,\chi^E\rangle_t}{c_2(t)},\\
&\frac{\langle\chi^E,\chi^E\rangle_t}{c_2(t)}
-\operatorname{mean}_{c_2}\!\left[
\left(\operatorname{mean}_{c_2}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right]\right)^2\right]\\
&=\frac{\langle\chi^E,\chi^E\rangle_t}{c_2(t)}
-\operatorname{mean}_{c_2}\!\left[
\left(\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}\right)^2\right]\\
&\quad+\operatorname{mean}_{c_2}\!\left[
\operatorname{Var}_{c_2}\!\left(
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right)\right]\ge0.
\end{aligned}
\tag{9}
\]
The complete electric Gram is an **upper bound**, not the exact
second moment of the scalar electric/current ratio. The first
difference on the right retains both the Cauchy–Schwarz deficit
at nonzero current transitions and the entire electric norm at
zero-current transitions. The last term is the complete conditional
scalar variance. No source mark is replaced by its conditional mean.

The full-current second moment needed for the other factor is exact:
\[
\begin{aligned}
\operatorname{mean}_{c_2}[\sinh^2E_{rs}]
&=\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)},\\
\cosh(tE_{rs}/2)\sinh^2E_{rs}
&=\frac{\cosh((t/2+2)E_{rs})
 +\cosh((t/2-2)E_{rs})-2\cosh(tE_{rs}/2)}4.
\end{aligned}
\tag{10}
\]
In the first line, \(N,m,g_N\), the physical partition and both
marks are fixed; only their separation changes. The zero-gap part
cancels in the numerator but remains in the denominator. For every
admitted \(N\), \(t-2\ge10\), \(t+2<N/2\), and the two
thermal exponents at either neighboring separation are at least
\(8\) and \(20\), respectively. Thus all three traces are
finite original traces on the same two-arc domain.

The gamma-zero ratio has square one on its positive-weight support.
Apply conditional scalar Cauchy–Schwarz to the covariance in (7),
then Cauchy–Schwarz to the complete gap sum. Use (9) only after
these conditional cancellations. This gives
\[
\begin{aligned}
&\left|\frac{G_+}{c_2}\operatorname{mean}_{c_2}\!\left[
\sinh E_{rs}\operatorname{Cov}_{c_2}\!\left(
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2},\,
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right)\right]\right|\\
&\le\frac{G_+}{c_2}\Bigg\{
\left[\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}
-\operatorname{mean}_{c_2}\!\left[
\sinh^2E_{rs}\left(\operatorname{mean}_{c_2}\!\left[
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right]\right)^2\right]\right]\\
&\qquad\times\left[
\frac{\langle\chi^E,\chi^E\rangle_t}{c_2(t)}
-\operatorname{mean}_{c_2}\!\left[
\left(\operatorname{mean}_{c_2}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right]\right)^2\right]\right]
\Bigg\}^{1/2}.
\end{aligned}
\tag{11}
\]
Both bracketed factors are nonnegative at the actual same-mass
signal. The first is exactly the mean of
\(\sinh^2E_{rs}\) times the conditional variance of the retained
gamma-zero sign. The second is the complete electric source Gram
deficit (9). Their vanishing or smallness is not assumed.

This is a relative estimate expressed entirely in original thermal
currents and conditional full-source means. It remains valid for
arbitrarily small positive gaps and zero current matrix elements.
It uses neither a universal polynomial cutoff nor a coefficient
bound divided by a guessed current lower bound. To certify an
endpoint sign by (6), its actual two between-gap terms must dominate
the explicitly displayed right side of (11), or the signed last
term must itself be evaluated. No such physical comparison is
obtained here.

## 5. Secondary derivative-current law and its exact disintegration

For comparison with the inherited derivative formulation, the
positive-gap probability weights are
\[
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}
\sinh E_{rs}\sinh(tE_{rs}/2)\|\langle r|T_\chi|s\rangle\|^2}
 {N^3Z_NG_+}.
\tag{12}
\]
Write \(\operatorname{mean}_{G_+}\), \(\operatorname{Cov}_{G_+}\)
and \(\Pr_{G_+}\) for the same operations with (12). Its density
relative to (3) is
\(\sinh E_{rs}\tanh(tE_{rs}/2)/(G_+/c_2)\).
It depends only on the gap. Consequently all conditional source
means and both conditional parity probabilities at any positive
gap are unchanged. The zero-gap part remains in the physical
normalization (3) and is not part of this auxiliary law.

The exact total covariance identity is
\[
\begin{aligned}
\frac{P}{(Z_Nc_2)^2}
={}&\left(\frac{G_+}{c_2}\right)^2
\operatorname{Cov}_{G_+}\!\left(
\coth(tE_{rs}/2)\operatorname{mean}_{G_+}\!\left[
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right],\,
\operatorname{mean}_{G_+}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \,\middle|\,E_{rs}\right]\right)\\
&+2\left(\frac{G_+}{c_2}\right)^2
\operatorname{mean}_{G_+}\!\left[
\coth(tE_{rs}/2)
\Pr_{G_+}(+1\mid E_{rs})\Pr_{G_+}(-1\mid E_{rs})\right.\\
&\qquad\left.\times\left\{
\operatorname{mean}_{G_+}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \middle|E_{rs},+1\right]
-\operatorname{mean}_{G_+}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \middle|E_{rs},-1\right]\right\}\right].
\end{aligned}
\tag{13}
\]
This is also the full two-history covariance of the gamma-zero
thermal row and the electric/current ratio. The factor
\((G_+/c_2)^2\) is essential. Conditioning on gap and parity
does not supply a sign for either term in (13).

There is no hidden lower-gap assumption in its moment statements.
For \(t\ge12\) and \(E_{rs}>0\),
\(\sinh E_{rs}\coth(tE_{rs}/2)\le\cosh E_{rs}\).
Hence
\[
\begin{aligned}
\frac{G_+}{c_2}\operatorname{mean}_{G_+}\!\left[
\left(\coth(tE_{rs}/2)
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2}
\right)^2\right]
&\le\frac{c_2(t-1)+c_2(t+1)}{2c_2(t)},\\
\operatorname{mean}_{G_+}\!\left[
\left(\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}\right)^2\right]
&\le\frac{A}{G_+}.
\end{aligned}
\tag{14}
\]
The first right side includes its zero-gap contribution, which can
only enlarge it. The second inequality again retains the complete
electric derivative norm at zero-current transitions. These are
finite physical moment bounds; no uniform relative smallness
follows. The first inequality was suggested independently by
`/root/conditional_scope` and derived here from the exact weight
conversion and monotonicity of \(\coth\) on positive arguments.

## 6. The gamma-zero-weighted history mismatch remains

The inherited polynomial residual, in its original two independent
common-momentum histories, is exactly
\[
\begin{aligned}
&\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:p_{r_1}=p_{s_1}=p_1\\\lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:p_{r_2}=p_{s_2}=p_2\\\lambda_{r_2}>\lambda_{s_2}}}
\frac{4(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
 (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}}{N^6Z_N^2c_2^2}
\sinh E_{r_1s_1}\sinh E_{r_2s_2}\\
&\quad\times\sinh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)
e^{-80N^3}
[(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2]\\
&\quad\times\|\langle r_1|T_\chi|s_1\rangle\|^2
[\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
 \langle r_2|T_\chi|s_2\rangle].
\end{aligned}
\tag{15}
\]
The complete orbit basis change preserves it. With (12), (15) is
\[
\left(\frac{G_+}{c_2}\right)^2
\operatorname{Cov}_{G_+}\!\left(
\coth(tE_{rs}/2)
\frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle}{\|\langle r|T_\chi|s\rangle\|^2},\,
e^{-80N^3}(\lambda_r-\lambda_s)^2\right).
\tag{16}
\]
Apply the same disintegration (13), retaining its two conditional
parity probabilities and replacing each displayed electric/current
ratio by the full second argument in (16). Its conditional means
are exactly
\[
\operatorname{mean}_{G_+}\!\left[
e^{-80N^3}(\lambda_r-\lambda_s)^2\mid E_{rs},\mathord\pm1\right]
=4e^{-80N^3}\sinh^2(E_{rs}/2)
\operatorname{mean}_{G_+}[\lambda_r\lambda_s\mid E_{rs},\mathord\pm1].
\tag{17}
\]
Thus its fixed-gap conditional term is twice the product of the
two parity probabilities, times \(\coth(tE_{rs}/2)\), times
\(4e^{-80N^3}\sinh^2(E_{rs}/2)\), times the difference of the
two complete conditional means of \(\lambda_r\lambda_s\),
with the same global \((G_+/c_2)^2\) and complete gap average.
The between-gap term retains the total conditional mean of that
geometric transfer factor. Gap ordering cannot remove it. The
unweighted relation \(P=0\) sets the electric covariance in
(13) to zero, not the different covariance (16).

## 7. Same-mass determinant and unchanged acceptance

The electric mean required at a numerator zero is exactly
\[
\begin{aligned}
\frac{A+C}{G_+}
&=\operatorname{mean}_{G_+}\!\left[
\operatorname{mean}_{G_+}\!\left[
\frac{\operatorname{Re}[\langle r|T_\chi|s\rangle^\dagger
 \langle r|T_{\chi^E}|s\rangle]}
 {\|\langle r|T_\chi|s\rangle\|^2}
 \middle|E_{rs}\right]\right],\\
\delta&=\frac{W(A+C)}{G_+}+\frac{c_1P}{Z_N^2G_+},\\
P=0\quad\Longrightarrow\quad
\frac{\widehat\delta}{(Z_Nc_2)^2}
&=\frac{W}{c_2^2}\frac{A+C}{G_+}.
\end{aligned}
\tag{18}
\]
Here \(W=c_1\partial_0^cc_1-c_2\partial_0^cc_2>0\) is the
inherited strict Wronskian and \(\widehat\delta=Z_N^2\delta\).
A zero covariance in (13) does not sign or make nonzero its
second argument's mean. Positivity of \(A\) and (9) does not
replace the signed \(A+C\). In particular (11) does not prove
determinant exclusion.

The exact signed quantities still to compute are the two
between-gap covariances in (6), the complete conditional difference
in (7) or its signal-scale bound (11), and the electric mean (18),
all at the same masses. Their original full-source definitions
are computable conditional sums or traces, but no certified
physical evaluations are supplied in this packet. No same-mass
endpoint sign bracket is established. The alternative remains
\[
\frac{P}{\widehat\delta}
=\frac{mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
 {W+c_1b_2-c_2b_1},\qquad
N\left|\frac{P}{\widehat\delta}\right|\longrightarrow0
\tag{19}
\]
on the original admissible regular sequence. No such sequence is
proved here. Resolvent mass comparison is developed separately
without altering these same-mass requirements. The direct Ward
lane, original Pfaffian coefficients, scalar Ward contact and
ledger are unchanged. No new completion credit is claimed.

## Verification and provenance

The companion verifier is one joined exact algebra method. It
checks generic complete-contraction covariance disintegration with
zero-gap current weight, both parity classes, the exact conditional
Gram determinant identity, the scalar second-moment/complete-Gram
distinction, both original arc orientations at all-symbolic even
and odd separations, and the independent weighted polynomial
history residual. Its indeterminates are complete scalar
contractions; no physical spinor coordinate is selected. It
assigns no thermal eigenvalue or physical source coefficient and
does not numerically certify a sign, margin or uniform estimate.
The analytic inequalities use complete source Gram positivity;
the finite symbolic check verifies their polynomial identities.
Every inherited source is byte-bound to the declared complete
input tree in `source_provenance.json`.

[source]: ../../b08_bv_longitudinal_20261130/haar/inputs/source_transfer_theorem.md
[density]: ../../b08_bv_two_gap_20261129/commutator/full_density_propagated_commutators.md
[ward]: ../../b08_bv_electric_row_20261129/signed/inputs/current_and_ward.md
[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[spectral]: ../../b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
[parity]: ../../b08_bv_longitudinal_20261130/parity/complete_physical_parity_resolution.md
[wronskian]: ../../b08_bv_momentum_gram_20261129/signed/inputs/physical_current_discrete_wronskian.md
