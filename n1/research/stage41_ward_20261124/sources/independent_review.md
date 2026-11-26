# Independent AI review of the complete density/source Ward comparison

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI reviewer: ChatGPT, GPT-6 Astra Pro, `/root/curved_scalar`.
Task: `stage41-ward-20261124`, Issue 104.
Scientific input: `510b290145227725715cff8cd36b0842652beb48`.

I did not author the source comparison or its verifier. This is a
distinct AI mathematical and scope review, not external human
refereeing or formal verification. My authored scalar result in this
packet is not being independently reviewed here.

**Decision: accept**
[canonical_norm_ward_comparison.md](canonical_norm_ward_comparison.md),
equations (1)–(20), including the clarified rooted-coordinate equation
(17a), at its stated conditional finite-terminal scope. I independently
reran [verify_canonical_ward_comparison.py](verify_canonical_ward_comparison.py)
successfully and obtained the same complete source digest as its author.
The theorem does not establish that the actual repeated physical output
meets its density/source smallness conditions, and it does not complete B08.

Reviewed byte pins:

| File | SHA-256 |
| --- | --- |
| canonical_norm_ward_comparison.md | `777e387e73df57af26ab4f3b3371b395e7f26207be99ae4d4e7cd97c877b92ee` |
| verify_canonical_ward_comparison.py | `d7d17edf767d37720cf5670dce99a04c0ec888c354b39877173f469bf4ff37aa` |

## 1. Full norms and the original signed reference functional

I independently retrieved the exact pinned
[C10 density norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/joint_density_norm.md),
whose file blob is `e76e609360bb4f870dbfb05d60d320cd97fd4436`.
Its mixed row size is precisely
\[
 2\|f\|_2+\sum_j\rho_j|c_j|.
\]
The proof in section 1 expands every Majorana/external-source choice
of such a row. The full complementary-Pfaffian estimate in
[the complete mass-mark theorem](../mass_marks/complete_mass_mark_bounds.md)
then gives the asserted bound directly in this decomposition norm.
There is no conversion of a global Hilbert row norm into an uncharged
sum of per-site norms.

For the canonical companion, an original degree-$2k$ insertion has
relative evaluation factor at most
\[
 \frac{1}{[4(m+8)]^k}\le1
\]
after its radius-two coefficient weight is included. The complete
mass derivative contributes the two terms
\[
 \frac{6V-k}{m+8},\qquad\frac{6V}{1+m}.
\]
The second term is the physical normalization derivative; it remains
at full source saturation. Both the ratio $(m+8)/(1+m)$ and the
displayed reciprocal sum decrease with $m>-1$. Thus the interval
constants in equations (2)–(3), evaluated at $m_-$, are valid for the
entire interval.

The two input metrics are treated separately. On external sources
alone their decomposition norm equals the weighted absolute coefficient
sum, so both produce the same output norm. The gauge supremum remains
outside the complete input-polynomial norm, as required by the original
C10 definition. No interchange with a stronger sum of separate
coefficient suprema is assumed.

These estimates permit arbitrary joint compact gauge coefficients
because the Pfaffian coefficient bound is pointwise and the denominator
is the original fully integrated positive Wilson partition. The
exponential factor $A_{\rm terminal}$ is retained. The stronger
time-slice transfer estimate is not used to erase that cost for a
different gauge-dependent source family.

## 2. Normalized values, complete mass derivatives and Lipschitz constants

The complete factorization (4) and its mass derivative are required
before applying the norm estimate. In particular $Q_0$ is explicitly
mass-independent, while every mass dependence of the actual transported
source dictionary remains in $R_j$ and $\partial_mR_j$.
The empty external coefficient of $Q_0$ is exactly one.

The denominator in (6) has modulus at least
\[
 1-A_{\rm terminal}r>0.
\]
Its derivative is bounded using
$\partial_m\langle1\rangle_m=0$ before the absolute estimate.
This produces the budget involving $r$, rather than an unnecessary
constant term from differentiating the normalized identity.

I independently subtracted the two quotients, differentiated their
complete difference, and checked both denominator powers. The numerator
difference is exactly (10). Its derivative includes the derivative of
the source-dependent difference, the derivative of the reference source
functional and the derivative of the scalar denominator difference.
The simplification in (8) is exactly
\[
\begin{split}
 &(1+2A_{\rm terminal})(1-A_{\rm terminal}r)
   +A_{\rm terminal}(1+A_{\rm terminal})r\\
 &\hspace{30mm}=1+2A_{\rm terminal}-A_{\rm terminal}^2r.
\end{split}
\]
The coefficient of the complete density derivative reduces using
$(1-A_{\rm terminal}r)+A_{\rm terminal}r=1$.
This verifies the exact derivative constant and the squared denominator
in (8), including all normalization terms.

For the individual functional bound (9), the same quotient calculation
reduces its two coefficients to $1+r$ and $1+A_{\rm terminal}$.
For the two-density Lipschitz comparison (14), the cancellation is
\[
 (1-A_{\rm terminal}r)+A_{\rm terminal}(1+r)
 =1+A_{\rm terminal}.
\]
The exponential difference bound in (15) follows from the integral of
the complete Banach-algebra exponential derivative. It is valid on the
specified common norm ball and retains the whole source-dependent even
interaction. The direct polynomial formulation remains available when
a full compact logarithm has not been constructed.

The proof correctly distinguishes a positive real physical denominator
from merely a nonzero complex denominator. Reality of the physical Ward
amplitudes is a separate condition for the real root theorem.

## 3. Original Ward sources, all spinor entries and the explicit budget

I independently retrieved
[the original PR75 condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md),
blob `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`, and its
[original current definitions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md),
blob `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.
The Ward prescription is the prior work of Claude Code, Anthropic
`claude-fable-5-2`, under Li Botao; this comparison does not introduce
an alternative mass condition.

The four original spinor insertions in (11), their sixteen external
tags, the two matrices $C,C\gamma_0$, and the time $t=N/3$ agree
with that prescription. The common minus sign between a left-source
cross coefficient and its ordered odd–odd insertion is preserved.
Each contraction matrix entry has modulus at most one. Since the full
coefficient norm already sums all cross entries with weight $\rho^2$,
the extraction bound is exactly $\rho^{-2}$, without another spinor
dimension factor.

I checked the canonical reference budget from the literal clover
definition. Its four differences each have operator norm at most two,
so the factor $1/8$ gives $\|F_{\mu\nu}\|\le1$. In the original
basis $T_a=-i\sigma_a/2$, the full color-vector norm is at most two.
The six planes in $\chi,S_0$ give row norm at most twelve, and the
three planes in $T_0$ give at most six. The two derivative slices are
distinct for the admitted periods and each has coefficient magnitude
one half. This gives the Euclidean row budgets in the table.

For each of the four output spinor positions, the sum of the canonical
row budgets is
\[
 \sqrt{12}(12+12V_s+12V_s+6V_s)
 =\sqrt{12}(12+30V_s).
\]
Multiplication by the four output positions, the common source radius
and the fermion radius two gives precisely
\[
 8\rho\sqrt{12}(30V_s+12).
\]
Both source exponentials in (13) therefore have the asserted norm
bound. Additional original tags, composite/contact factors and physical
rescaling factors still require their stated complete budgets. Equation
(13) is not applied to an unspecified larger source family.

The mass-derivative factor in (3) exceeds one on (1), so the explicit
caps (12) dominate values as well as derivatives for both functionals.
They do not supply the distinct determinant, endpoint and slope margins
of the mass theorem.

## 4. Global versus rooted bounds and complete reference conversion

Equations (17)–(17a) retain the complete terminal volume factor.
The empty-support term is a whole source polynomial, not just an
unmarked vacuum scalar. Source-only contacts cannot be removed by the
cancellation of a common source-independent vacuum factor.

The clarified graph statement is necessary and correct: equation
(16) is a global-norm Lipschitz constant. For nonempty rooted
interaction coordinates the coefficient is $VK_{\rm amp}$; the
separate empty-support coefficient is $K_{\rm amp}$. Thus the
global constant is not silently copied into a differently normalized
backward graph metric.

I multiplied the two full density multipliers in (18)–(19).
Their powers of two, gauge marginal, scalar gauge exponential,
complete fermion quadratic and source inverse cancel exactly. The
positive-sign quadratic in (19) is required. In particular the
conversion keeps the field-dependent scalar compensation and the
full original-source descendants before integration.

The canonical Gaussian estimate is an entry bound in the original
basis. For dimension $12V$, Cauchy–Schwarz gives
\[
 \sum_{p,q}|[C(D_W-2)]_{pq}|
 \le(12V)^{3/2}\|C(D_W-2)\|.
\]
Each directional Wilson hopping term is unitary, including the thermal
seam sign. Since $m+2>0$ on the stated domain,
\[
 \|D_W(m)-2\|\le m+2+4=m+6.
\]
Counting each skew pair once and retaining the radius-two weight
gives $2(12V)^{3/2}(m+6)$, with derivative cost
$2(12V)^{3/2}$. The sharper factors $24V(m+6)$ and $24V$ are
correctly confined to the invariant decomposition metric. No canonical
unitary-invariance claim is made.

The bounds $0\le S_W\le48V$ and the last-kernel density bounds
retain their full factors in (20). Its second line differentiates
both the density difference and the inverse reference multiplier.
The assumption that the coupling, gauge marginal and $Q_0$ are fixed
under this mass derivative is explicit. An application with additional
mass dependence must retain those additional derivative terms.

The reviewed version of (20) now bounds the actual quantities
$\sup_J\|R_j-1\|$ and $\sup_J\|\partial_mR_j\|$, and chooses its
right sides as the budgets $r,w$. This resolves the draft's ambiguous
inequality direction for already-chosen upper budgets.

## 5. Independent exact replay

I executed from the repository root:

```sh
python3 -I -B n1/research/stage41_ward_20261124/sources/verify_canonical_ward_comparison.py
```

The [certificate](canonical_ward_comparison_certificate.json) reports
`passed`. It retains all twelve Majorana generators, all sixteen
external generators, and every one of the 65,536 external labels in
each complete checked family. There is no polynomial-degree cutoff.
The resulting complete source digest is
`dfbfe7df4514dbe8d48417a47aba1743772c44174a95721b0c2be64732d7298f`.

| Exact check | Count |
| --- | ---: |
| Complete external labels across nine families | 589824 |
| Independent Pfaffian coefficient checks | 12288 |
| Independent Pfaffian derivative checks | 12288 |
| Complete canonical basis evaluation/derivative bounds | 24576 |
| Quotient and full derivative identities | 786432 |
| Common vacuum value and derivative cancellations | 786432 |
| Whole-polynomial norm inequalities | 45 |
| Six-amplitude bounds | 234 |
| Full saturation controls | 12 |
| Source-only matching counterexamples | 3 |
| Full source/quadratic/scalar inverse controls | 10 |

I also read the verifier. The exterior products retain their signs,
the Gaussian coefficients are independently checked by recursive
Pfaffians, and every canonical insertion is tested before the full
source norm estimates. The normalized derivatives include both the
inserted derivative and the partition derivative.

The source-only control has identical source-free action and
denominator but changes the first selected amplitude by
$2^{-20}(1+m)$ and its derivative by $2^{-20}$. It is a useful exact
test of why matching only the action cannot establish the original
source dictionary. The example retains quadratic, quartic, sixth-degree
and saturated fermion terms, coincident rows, pure-source contacts and
the top external coefficient.

These are finite exterior-algebra controls at the three declared
masses. Their reference evaluation constants are independently checked
for those specimens; they are not physical compact Wilson ensemble
measurements. The analytic proof and its imported physical mass-mark
theorem supply the general signed-measure bounds.

## 6. Accepted scope and remaining physical input

The comparison is accepted for either stated complete norm, with the
actual source radii, global/reference conversion costs and rooted
volume factors retained. The arbitrary joint gauge dependence and
all source contacts and saturation coefficients stay in the theorem.

The missing physical assertion is still that the actual repeated
output and its original source descendants satisfy the displayed
smallness, derivative and reference-matching tests on one admitted
mass interval, together with the independent Ward margins and
all-step hypotheses. Fixed terminal geometry does not prove those
ultraviolet-uniform input bounds. This review supplies no additional
B08, C14, C15 or continuum completion credit.
