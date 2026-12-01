# Relative thermal control of the complete physical current

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro, with component authors and
distinct internal AI reviewers identified in the individual files.
Issue 149, task cliff40-15, original Wilson–Majorana B08.3, PR239.

**Result:** the midpoint current bounds the complete thermal correction
in actual-current units. This gives an exponentially small relative
bound for the full mixed electric row, both original Ward products,
the joint coefficient Gram, and the sufficient residual threshold.
The physical source residual itself is not bounded by that threshold.
New completion credit is zero; the reviewed lane remains
**1011/25 = 40.44**. The requested 40.45 remains unproved.

## Exact physical scope

The input is a0d2b249f0bc2a78b6a6118509a11c04936bf430,
tree fbe517c929d013083b12e4d8b0018a7dc37fdda9.
The separately imported positive-endpoint frequency theorem is PR207
at 375d6163f41b28920b69e719b300b5aaa38eb3a5.
[The provenance registry](input_provenance.json) binds eight exact
source blobs, including the unchanged ledger and original condition.

The physical family is unchanged:

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,\qquad
g_N^2=1/\log N,\quad\beta_N=4\log N.
\]

All four spinor outputs, common momenta and multiplicities, both thermal
arcs, independent histories, ordered equal-gap ordinary contributions,
Pfaffian coefficients and source contacts remain. The midpoint is an
auxiliary readout for a bound; the original target time remains \(N/3\).
No replacement local current or orientation-independent residual is
introduced.

## Complete midpoint theorem

[The midpoint calculation](thermal/complete_midpoint_thermal_control.md)
proves the exact finite bound

\[
\begin{aligned}
0<&\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2
<\frac2t c_2(\lfloor N/2\rfloor).
\end{aligned}
\]

The sum is exactly the complete second-coth-moment excess.
The inherited transfer quantities and original source have their
definitions in the linked proof. The scalar constant is sharp at
vanishing positive gap. The proof also gives the exact sharp
first-moment constants at both parities and a weighted Cauchy–Schwarz
bound for the complete mixed electric row. It then bounds both
original numerator and determinant errors, with independent histories.

At the fixed positive endpoint \(m=1/2592\), the imported physical
frequency and inverse bounds give

\[
\limsup_{\substack{N\to\infty\\3\mid N}}
\left[
\frac{2G_+c_2(\lfloor N/2\rfloor)}
 {t[G_+^2-(\partial_0^cc_1)^2]}
\right]^{1/N}
\le\left(\frac{2592}{2593}\right)^{1/6}<1.
\]

The denominator is positive eventually at that endpoint. The finite
midpoint inequalities hold on the entire signed cap; this relative
rate is asserted only at the fixed positive endpoint. Every admitted
period is covered eventually, including both parities.

## Complete joint coefficient theorem

[The joint calculation](joint/complete_joint_gram_midpoint_control.md)
expands the original numerator and determinant coefficient Gram.
Its thermal correction is an exact positive rank-one matrix.
A direct matrix identity gives the optimal common relative factor;
the explicit bound for that factor is

\[
1+\frac{2G_+c_2(\lfloor N/2\rfloor)}
{t[G_+^2-(\partial_0^cc_1)^2]}.
\]

The same factor controls the conservative sufficient residual threshold
and the threshold using the complete positive numerator reference.
Both determinant references have the same relative rate. The estimate
concerns the full coefficient columns and references; it does not
restrict a physical spinor or remove a remainder.

## Verification and review

| Calculation | Primary exact check groups | Frozen receipt |
| --- | ---: | --- |
| Midpoint kernels, full mixed row, original products | 2 | [Thermal receipt](thermal/midpoint_thermal_receipt.json) |
| Joint Gram, thresholds, both determinant references | 2 | [Joint receipt](joint/joint_gram_midpoint_receipt.json) |

Both programs retain complete complex four-spinor arrays at
\(N=36,39,42,45\). They check original integer-power arcs, centered
differences, ordered equal-gap terms, distinct common momenta, and
independent-history products with exact arithmetic. Negative controls
detect invalid deletions. These are algebra fixtures; they do not
compute physical transfer eigenvalues or a Haar integral. Uniform and
limiting assertions follow from the analytic arguments and pinned
physical inputs.

[The distinct whole-calculation review](reviews/whole_math_review.md)
binds both frozen proofs, programs and receipts.
[The acceptance review](reviews/acceptance_review.md) checks scope,
source provenance and the unchanged criterion. The scope reviewer
contributed identified mathematical sharpenings and does not claim
independent mathematical review of those contributions. Reviews are
internal AI reviews, not external human refereeing or verification in
a formal proof system.

From a complete checkout, with the external scientific input checked
out at the immutable commit above:

~~~sh
python -I -B docs/maintenance/research_index.py --check
python -I -B n1/research/cliff40_20261126/15/b08_bv_relative_thermal_20261201/verify_packet.py --external-input-root ../pr207-inputs --require-checkouts
git diff --exit-code
~~~

The gate checks all frozen packet bytes, the dedicated workflow and
eight source blobs, then replays all four groups and compares stdout
byte for byte with the saved receipts. The workflow pins Python 3.12
and SymPy 1.14.0. Passing checks verify this packet's calculations;
they do not supply the missing signed physical estimate.

## Remaining acceptance

The actual full electric–magnetic alignment residual must still
satisfy the original source-relative condition, or an admissible
regular mass sequence must satisfy

\[
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|\longrightarrow0.
\]

The residual route does not require exact roots, uniqueness, a spectral
gap, or extra positivity. Its finite regular prefix and eventual
small-residual condition retain the original scope. Neither required
supplier is established here. Scoring and original acceptance remain
unchanged.
