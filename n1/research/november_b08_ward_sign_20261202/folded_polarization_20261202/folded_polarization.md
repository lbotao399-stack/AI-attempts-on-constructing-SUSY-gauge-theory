# Folded spin polarization in the complete original Ward readers

Task `cliff40-16`, Issue 150, PR292, original Wilson–Majorana B08.3.3.
Human operator: 李博滔 / Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/null_reader_algebra`, 2026-12-02. Instruction revision:
`496b64b7c802cf87e13431a8b22630ea45a352a2`; scientific input:
`cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a`.
The independent internal AI review is recorded separately.

The physical parameters remain

\[
m=-\frac12,\qquad \beta=4\log N,\qquad
3\mid N,\quad N\ge36,\quad t=N/3.
\]

The inherited folded clock variable is `h=N/2-t=N/6`. The complete
native scalar slope `G_+=-partial_0^c c_2` is strictly positive by
[the native endpoint proof][slope]. The following stronger interval
for the **original signed reader** holds without assuming positivity
of the Ward matrix:

\[
\boxed{
\left|\frac N6\,\partial_0^c c_1(t)+c_1(t)\right|
<\frac N6\,G_+-c_2(t)+c_2(N/2).}
\tag{1}
\]

In particular,

\[
\boxed{
G_+-|\partial_0^c c_1|
>\frac6N\,[c_2(t)-|c_1(t)|-c_2(N/2)].}
\tag{2}
\]

The midpoint on the right is the same original source quadratic form
with the same period and partition. At odd admitted periods its two
positive transfer powers are defined by spectral calculus. The Ward
clock remains `t=N/3`. Equation (2) therefore gives a sufficient
actual-reader comparison:

\[
c_2(t)-|c_1(t)|\ge c_2(N/2)
\quad\Longrightarrow\quad
G_+>|\partial_0^c c_1|.
\tag{3}
\]

The premise in (3) has not been proved for the physical family. The
other new formulas below identify the exact complete opposite-parity
balance and its two-history variance. They neither assign that balance
a sign nor prove the required negative Ward numerator.

## 1. Complete source, original normalization and inherited folding

Use the original two-step current mark `T_chi`, its four free output
spinor labels, and its complete Majorana adjunction from [slope],
equations (3)--(6). For every unordered transition with
`lambda_r>lambda_s>0`, the inherited coefficients are

\[
\begin{aligned}
b_j&=\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
 \langle r|T_\chi|s\rangle^\dagger
 \langle r|T_\chi|s\rangle,\\
a_j&=-\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
 \langle r|T_\chi|s\rangle^\dagger\gamma_0
 \langle r|T_\chi|s\rangle,\qquad
E_j=\log(\lambda_r/\lambda_s).
\end{aligned}
\tag{4}
\]

The full spinor contractions in (4) include the electric and magnetic
marks and their interference. The source theorem fixes both original
canonical orders. It retains the differentiated density, cubic,
Wilson, clover and contact terms. No color contraction is replaced by
an auxiliary tensor square. The original antiperiodic physical trace
and signed gauge–Majorana source normalization are unchanged.

Equal-eigenvalue terms have `E_j=0`, `a_j=0` and their entire
nonnegative ordinary coefficient `b_j`. The exact complete fold is

\[
\begin{aligned}
c_2(t)&=\sum_jb_j\cosh(hE_j),&
c_1(t)&=\sum_ja_j\sinh(hE_j),& |a_j|&\le b_j,\\
G_+&=\sum_jb_j\sinh E_j\sinh(hE_j),&
\partial_0^cc_1(t)&=-\sum_ja_j\sinh E_j\cosh(hE_j),&
c_2(N/2)&=\sum_jb_j.
\end{aligned}
\tag{5}
\]

This folding and its complete source interpretation are inherited from
[the discrete Wronskian proof][wronskian]. The positive slope weight
in (5) and the complete parity covariance were already used in
[the original longitudinal covariance calculation][covariance]; they
are not new constructions here. The added statements are (1)--(3), the
explicit parity competition (12)--(14), and the exact variance budget
(15)--(18).

All sums below are the complete sums. Their absolute convergence is
controlled by the original neighboring-time traces: in particular,
`sum b_j sinh(E_j) cosh(h E_j) <= c_2(t-1)` and
`sum b_j <= c_2(t)`. Products of these finite positive sums dominate
the two independent histories. No lower spectral gap is assumed.

## 2. Strict interval for the original reader

For `h>=1` and `E>0`,

\[
\begin{aligned}
h\sinh E&>\tanh(hE),\\
e^{hE}-1-h\sinh E&>0.
\end{aligned}
\tag{6}
\]

The first line follows from `sinh E>=E` and `hE>tanh(hE)`.
For the second line the expression is zero at `E=0`, while its
derivative is `h(e^(hE)-cosh E)>0` for `E>0`. Therefore

\[
\begin{aligned}
0<&\ h\sinh E\cosh(hE)-\sinh(hE)\\
<&\ h\sinh E\sinh(hE)-\cosh(hE)+1.
\end{aligned}
\tag{7}
\]

The difference between the second and first expressions is exactly
`1-(1+h sinh E)exp(-hE)>0`. Apply the triangle inequality to the
complete signed sum in (5), with no condition on the signs of `a_j`:

\[
\begin{aligned}
&hG_+-c_2(t)+c_2(N/2)
 -|h\partial_0^cc_1+c_1|\\
&\quad\ge\sum_jb_j
 \bigl[1-(1+h\sinh E_j)e^{-hE_j}\bigr]>0.
\end{aligned}
\tag{8}
\]

Every zero-energy term is exactly zero in (8). The inherited actual
noncommutation theorem supplies a positive-energy transition of
nonzero weight, so the full sum is strictly positive. This proves
(1). The ordinary triangle inequality
`h|partial_0^c c_1| <= |h partial_0^c c_1+c_1|+|c_1|`
gives (2), including the non-strict premise in (3).

Equation (8) also quantifies the strict slack. It does not infer a
numerical uniform rate from noncommutation. Its scalar coefficients
are exact at every required `N`, including odd `N`.

The inherited complete midpoint comparison is

\[
c_2(N/2)^2\le c_2(t)^2-c_1(t)^2.
\tag{9}
\]

It gives a bound using only the original-clock readers:

\[
\boxed{
G_+-|\partial_0^cc_1|
>\frac6N\left[
c_2-|c_1|-\sqrt{c_2^2-c_1^2}\right].}
\tag{10}
\]

The bracket in (10) is nonpositive unless `c_1=0`. It is a controlled
deficit bound, and at `c_1=0` it proves a strictly positive joint
slope. No vanishing of the actual physical `c_1(t)` is asserted.
Both (10) and the earlier sharp scalar envelope remain valid:

\[
G_+-|\partial_0^cc_1|
\ge-\frac6{N+6}
 \left(\frac{N-6}{N+6}\right)^{(N-6)/12}
 \sqrt{c_2^2-c_1^2}.
\tag{11}
\]

One can use the stronger of these two lower estimates. Equation (10)
retains the observed current polarization and improves (11) whenever
its displayed right side is larger. The sufficient original-clock
three-reader Gram comparison, using `c_2(t-2),c_2(t),c_2(t+2)`, is
proved separately in [the companion original-clock note][clock].

## 3. Exact competition of both physical parity classes

The complete physical parity symmetry is inherited from [parity].
Its construction commutes with the entire transfer, preserves the
original Gauss space, Haar integration, source orders, and temporal
seams, and carries each of the complete `chi`, `chi^E`, `chi^B` marks
to `i gamma_0` times itself. The [native source companion][native]
audits its domain at `m=-1/2`; the needed density condition is
`B_m>0`, valid for `m>-1`.

Use the complete transfer/parity eigenbasis, retaining all states on
every paired momentum orbit. Generic momentum and parity are not
assumed to be simultaneous labels. In this full basis every nonzero
positive-energy transition obeys `a_j=b_j` or `a_j=-b_j`.
This is a basis identity for the entire physical spinor, not a new
restriction of the current. In particular `b_j^2-a_j^2=0` for each
resolved positive-energy pair; a strictly positive per-pair spin
deficit cannot be assumed.

With the exact inherited minus sign in `a_j` in (4), (5) gives

\[
\begin{aligned}
G_+-\partial_0^cc_1
&=\sum_{j:a_j=b_j}b_j\sinh E_j\,e^{hE_j}
 -\sum_{j:a_j=-b_j}b_j\sinh E_j\,e^{-hE_j},\\
G_++\partial_0^cc_1
&=\sum_{j:a_j=-b_j}b_j\sinh E_j\,e^{hE_j}
 -\sum_{j:a_j=b_j}b_j\sinh E_j\,e^{-hE_j}.
\end{aligned}
\tag{12}
\]

The displayed partitions are exhaustive on nonzero slope weights;
equal-energy states retain their full weight in (5) and have exactly
zero centered-derivative contribution. Both forward classes and both
reverse classes occur in (12). Hence the full joint slope is positive
if and only if **both** displayed forward sums exceed their opposite
reverse sums. Neither parity symmetry nor scalar `G_+>0` assigns that
comparison a sign.

Equivalently, the exact complete balance is

\[
\boxed{\begin{aligned}
G_+-|\partial_0^cc_1|
={}&2\min\left\{
\sum_{j:a_j=b_j} b_j\sinh E_j\cosh(hE_j),\quad
\sum_{j:a_j=-b_j} b_j\sinh E_j\cosh(hE_j)
\right\}\\
&-\sum_jb_j\sinh E_j\,e^{-hE_j}.
\end{aligned}}
\tag{13}
\]

The reverse thermal cost in (13) is not set to zero. The sharp
coefficient from [slope] gives its complete bound

\[
0<\sum_jb_j\sinh E_j\,e^{-hE_j}
\le\frac{(h-1)^{(h-1)/2}}{(h+1)^{(h+1)/2}}\,c_2(N/2).
\tag{14}
\]

The strict left side follows from the actual nonzero scalar slope.
A quantitative lower bound on the smaller full class sum in (13),
large enough to pay (14) or the exact cost, is still missing.

## 4. Full independent-history variance and its thermal cost

The following identity is valid in any complete source basis with
`|a_j|<=b_j`, before the parity resolution. Terms containing a ratio
are evaluated for `b_j>0,E_j>0`. A zero source or zero-energy term has
exactly zero slope weight and contributes zero to these terms; it
remains in the undifferentiated current and its normalization in (5).

\[
\begin{aligned}
G_+^2-(\partial_0^cc_1)^2
={}&G_+\sum_j\frac{b_j^2-a_j^2}{b_j}
 \sinh E_j\sinh(hE_j)\\
&+\sum_{i<j}b_ib_j\sinh E_i\sinh E_j
 \sinh(hE_i)\sinh(hE_j)
 \left[
 \frac{a_i}{b_i}\coth(hE_i)
 -\frac{a_j}{b_j}\coth(hE_j)
 \right]^2\\
&-G_+\sum_j\frac{a_j^2}{b_j}
 \frac{\sinh E_j}{\sinh(hE_j)}.
\end{aligned}
\tag{15}
\]

To verify (15), expand the square in its second line over the two
independent complete histories. The two diagonal square sums give
`G_+ sum_j (a_j^2/b_j) sinh(E_j) cosh(h E_j)^2/sinh(h E_j)`;
the cross product gives `-(partial_0^c c_1)^2`. Subtract the final
line using `cosh(hE)^2-1=sinh(hE)^2`; the remaining diagonal term
combines with the first line to give `G_+^2`. Combining the two
ordered off-diagonal histories gives the single `i<j` sum; there
is no additional factor one half.

The final line has the explicit complete bound

\[
\begin{aligned}
0\le
G_+\sum_j\frac{a_j^2}{b_j}
 \frac{\sinh E_j}{\sinh(hE_j)}
&\le\frac{G_+}{h}\,c_2(N/2)\\
&\le\frac{6G_+}{N}\sqrt{c_2^2-c_1^2}.
\end{aligned}
\tag{16}
\]

Here `sinh(hE)>=h sinh E` for `h>=1`, and `a_j^2<=b_j^2`.
The entire second moment in (15) has the explicit bound

\[
\sum_j\frac{a_j^2}{b_j}\sinh E_j
 \frac{\cosh(hE_j)^2}{\sinh(hE_j)}
\le G_++\frac{c_2(N/2)}h
\le c_2(t-1)+\frac{c_2(N/2)}h.
\tag{16a}
\]

This includes arbitrarily small positive energies. Thus the full independent products and
the completed squares are legitimate finite sums or convergent sums;
no spectral window is substituted for the complete integral.

In the complete physical parity basis the first line of (15) is
exactly zero. Its remaining positive term separates, with every
history retained, as

\[
\begin{aligned}
G_+^2-(\partial_0^cc_1)^2
={}&\sum_{\substack{i<j\\a_i a_j>0}}
 b_ib_j\sinh E_i\sinh E_j\sinh(hE_i)\sinh(hE_j)
 [\coth(hE_i)-\coth(hE_j)]^2\\
&+\sum_{\substack{i<j\\a_i a_j<0}}
 b_ib_j\sinh E_i\sinh E_j\sinh(hE_i)\sinh(hE_j)
 [\coth(hE_i)+\coth(hE_j)]^2\\
&-G_+\sum_jb_j\frac{\sinh E_j}{\sinh(hE_j)}.
\end{aligned}
\tag{17}
\]

Thus the comparison can also be stated in the original strictly
positive scalar slope weight: the two complete variance terms in
(17) must exceed the full thermal term. Since `G_+>0`, division by
`G_++|partial_0^c c_1|` is legitimate and gives exactly

\[
G_+-|\partial_0^cc_1|
=\frac{G_+^2-(\partial_0^cc_1)^2}
 {G_++|\partial_0^cc_1|}.
\tag{18}
\]

No positive sign is assigned to the numerator in (18). In particular,
energy variation within a single parity class can make its variance
strict while (13) remains negative. Only the entire variance minus
the thermal cost is relevant.

## 5. Exact remaining physical obligation and verification scope

The native source companion finds no background-uniform odd-mode gap
that can replace the source-specific comparison in (12). Its exact
rough-link diagnostic keeps the original color–fermion contraction;
it does not determine either integrated parity class mass. The
companion original-clock note gives another sufficient condition for
the same reader inequality through the full ordinary three-reader
Gram. Neither condition is yet verified on the required coupling
family.

The earlier positive-weight heavy-residual estimate requires
`G_+>|partial_0^c c_1|` in addition to its complete changed-source
bound. This premise belongs to that norm route. The [companion
midpoint folding][clock] retains the exact original signed pairing
and uses a complete ordinary Gram determinant without requiring
positivity of the Ward matrix; its full residual comparison remains
to be supplied. Equations (1)--(18) do not replace the original
current, its Ward matrix, its signed partition, or either missing
residual estimate.
In particular they do not prove

\[
P_N(-1/2,4\log N)<0\qquad(3\mid N,\ N\ge36).
\tag{19}
\]

The author replay passed **1,424 exact assertions** on **25 complete
four-state, four-output fixtures**, with **6,400 independently paired
ordered histories**. The 22 fully parity-covariant fixtures and three
complex mixed-spinor fixtures retain both thermal orientations and
all zero-energy contributions. Eight fixtures use odd admitted periods.
Three realize equality in the premise of (3) with a strictly positive
joint slope. The program imports only native matrix-construction
helpers from the immutable donor; no inherited verifier group or
fixture runner is invoked or counted. All five source byte counts,
SHA-256 values and Git blobs are audited before these calculations.

Run from this directory with the complete immutable source cache:

```sh
python3 -I -B verify_folded_polarization.py \
  --source-cache /absolute/path/to/source-cache \
  --output folded_polarization_receipt.json
```

The companion manifest and receipt bind the executed code and proof.
These finite fixtures do not evaluate the
interacting gauge integral, prove a uniform parity-class lower bound,
or constitute Lean verification. No score increase is claimed.

[slope]: ../reader_slope_20261202/spectral_reader_slope.md
[native]: native_source_polarization.md
[clock]: midpoint_folded_ward_bound.md
[wronskian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_momentum_gram_20261129/signed/inputs/physical_current_discrete_wronskian.md
[parity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/parity/complete_physical_parity_resolution.md
[covariance]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
