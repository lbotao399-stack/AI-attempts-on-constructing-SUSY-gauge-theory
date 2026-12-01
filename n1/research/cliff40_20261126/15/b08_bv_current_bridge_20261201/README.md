# Complete-current margins and the conditional source comparison

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro; authors and distinct internal
AI reviewers are identified in the individual notes and reviews.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3, PR239.

**Result:** exact one-sided numerator and determinant decompositions,
and an actual conditional obstruction to a proposed source comparison.
No physical endpoint sign or admissible small-ratio mass sequence is
proved. The reviewed score remains `1011/25 = 40.44`; new credit is zero.
The requested 40.45 target remains open under the unchanged criteria.

## Physical input and full-source scope

The active input is `890995fbbfb84c8b839ad648dcfa45799e28498f`;
its tree is `b144aa5a3eb97fe8e290f8499b805d5ce0c5c4d5`.
The separately inspected PR207 input is
`375d6163f41b28920b69e719b300b5aaa38eb3a5`.
[The provenance registry](input_provenance.json) binds fifteen exact
source blobs, including the unchanged ledger and original acceptance.
Recent PR207 susceptibility and reconstruction results are inputs,
not new results of this packet.

The original family remains

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad g_N^2=1/\log N,\qquad\beta_N=4\log N.
\]

Every signed identity retains the complete original current, both
thermal arcs, all four spinor outputs and the independent histories.
The conditional calculation integrates the complete original core
variables with the stated positive replacement law and preserves its
comparison error with the original full law.

## New calculations

### One-sided original numerator

[The complete numerator calculation](signed/full_spinor_endpoint_margin.md)
expands the original electric row using the full residual
`chi^E - chi^B - gamma_0 chi`. Its reference is a nonnegative double
sum over independent histories. When
`G_+ >= |partial_0^c c_1|`, it is bounded below by
`G_+^2 - (partial_0^c c_1)^2`. The existing positive-endpoint frequency
theorem supplies the strict slope inequality eventually at
`m=1/2592`; a Wronskian sign by itself does not supply it.

The complete residual-square identity has no mixed electric–magnetic
term. Its reverse coherent orientation carries the opposite residual
sign. The note retains this distinction and gives the exact coefficient
norm and thermal correction. The remaining sufficient physical sign
condition is the displayed residual-to-current inequality in that note;
it is not proved by the rearrangement.

### Paired original determinant

[The complete determinant calculation](signed/full_spinor_determinant_margin.md)
has three nonnegative full kernels: an energy-sum term, a symmetrized
energy-difference term, and the ordered equal-gap ordinary-current term.
Under the same strict slope condition its reference is strictly
positive for either orientation. The actual determinant also contains
the fully signed residual, with the original mixed coefficient intact.
The joint numerator/determinant error Gram determinant is exactly the
two-column current Gram determinant times `W^2`. No remainder margin
or physical determinant exclusion is inferred from positivity of the
reference alone.

### Actual conditional means and second moments

[The conditional calculation](conditional/complete_two_core_mean_comparison.md)
uses the positive two-core law at `m=1/2592`. At identity exterior,
global adjoint covariance makes each complete separately averaged
electric or magnetic core-to-face response zero. The actual magnetic
response has strictly positive conditional second moment. An original
period-three gauge field proves nonvanishing; the proof retains all
four spinor outputs and both faces and uses the full Wilson
Laurent-symbol determinant. Multiplication by the full exterior inverse
preserves zero mean and strict positive second moment.

Continuity extends arbitrarily small mean-square/second-moment ratios
to positive-measure exterior neighborhoods. Therefore no positive
uniform conditional lower comparison is available, even at a fixed
cutoff. This excludes that particular intermediate estimate. It does
not exclude a comparison after the actual exterior integration or
establish any original signed endpoint.

### Direct absolute bound on the same residual

[The susceptibility bridge](signed/complete_residual_susceptibility_bridge.md)
relates the full folded residual to the original two minority ordinary
correlators, retaining both arcs. The imported critical-spin
susceptibility therefore bounds this same residual absolutely.
The note separates that analytic bound from the unproved comparison
with the actual current margin. It introduces no additional executable
check count or completion credit.

[The absolute-budget obstruction](signed/absolute_susceptibility_budget_obstruction.md)
uses the separately imported positive-mass-cap decay estimate. On its
compatible cubic refinements the displayed susceptibility upper budget
eventually exceeds the entire sufficient numerator threshold. Thus
that particular upper budget cannot certify the sign criterion. This
is not a lower bound on the actual residual and does not disprove the
physical sign. Its [distinct review](reviews/budget_obstruction_review.md)
checks the constants, cutoff scope and direction of the implication.

## Exact verification and distinct reviews

| Calculation | Primary exact groups | Distinct mathematical review |
| --- | ---: | --- |
| Full numerator and residual identities | 5 | [Numerator review](reviews/numerator_review.md) |
| Full determinant kernels and joint Gram | 2 | [Determinant review](reviews/determinant_review.md) |
| Complete conditional-response identities | 3 | [Conditional review](reviews/conditional_review.md) |

The finite programs check the exact identities they execute. They do
not evaluate a full interacting or conditional Haar integral. The
all-length conditional statement is an analytic symmetry, inverse and
positive-support argument. The separate analytic susceptibility bridge
is reviewed in [its review](reviews/susceptibility_bridge_review.md).
The [scope review](reviews/acceptance_review.md) distinguishes these
results from the unchanged physical acceptance. All reviews are
internal AI reviews, not external human refereeing or formal
proof-system verification.

From a complete checkout, with the PR207 input checked out at the
immutable commit above, run:

```sh
python -I -B docs/maintenance/research_index.py --check
python -I -B n1/research/cliff40_20261126/15/b08_bv_current_bridge_20261201/verify_packet.py --external-input-root ../pr207-inputs --require-checkouts
git diff --exit-code
```

The gate verifies all frozen file hashes, the dedicated workflow,
fifteen source blobs and all three saved receipts, then replays the ten
exact groups without modifying the research files. The workflow uses
Python 3.12 and SymPy 1.14.0. A successful workflow establishes those
checks, not the missing physical sign.

## Remaining acceptance

An actual endpoint supplier must satisfy the original common-family
and cutoff requirements. The eventual positive reference proved here
does not settle its signed error or the finite prefix. The residual
route still requires actual regular masses satisfying

\[
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|\longrightarrow0.
\]

No extra positivity, uniqueness, gap, or exact-root requirement is
added to that route. The canonical scoring files and the separate
direct Ward work are unchanged.
