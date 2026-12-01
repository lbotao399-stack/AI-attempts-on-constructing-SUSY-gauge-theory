# Complete original positive endpoint and current forms

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Authors and reviewers: ChatGPT, GPT-6 Astra Pro, separately attributed
below. Issue 149, cliff40-15, original Wilson–Majorana route, PR239.
Exact input: `38a2fa6955acf2749efdc01bd12a8e0d4ea0123f`, tree
`aa1792dfd409175b4cd509131cb366b47bf0f389`.

## Actual positive endpoint

The [complete-polynomial theorem](mass/complete_heavy_mass_polynomial_margin.md)
constructs, for every original required cutoff,

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad g_N^2=1/\log N,
\]
\[
m_N^+=1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3}.
\]

At that explicit integer mass the original complete quantities obey

\[
P_N(m_N^+)
\ge\frac{288(m_N^+)^{12N^4-2N/3-1}}
 {N^{192N^4}(416\log N)^{4N/3}}>0,
\]
\[
\widehat\delta_N(m_N^+)
\ge\frac{288(m_N^+)^{12N^4-2N/3-2}}
 {N^{192N^4}(416\log N)^{4N/3}}>0.
\]

The original signed partition is strictly positive on the entire
common auxiliary interval \([-1/2592,m_N^+]\). Both sign sides
share that interval and the same coupling in the
[construction manifest](construction_manifest.json). The lower
side's sign remains unproved.

The proof imports the already established highest coefficients,
then bounds every remaining coefficient. On the auxiliary complex
circle \(|m|=16\), complete source-row estimates give

\[
|P_N(m)|,\ |\widehat\delta_N(m)|\le288\cdot24^{12N^4}.
\]

Cauchy's coefficient formula and the exact integer above give the
strict actual-mass margins. This uses all original fields, clover
leaves, thermal images, four spinor outputs and both independently
integrated histories. No interacting gauge quadrature is needed.

The [distinct mathematical acceptance review](reviews/positive_endpoint_acceptance_review.md)
and its [bound receipt](reviews/positive_endpoint_acceptance_receipt.json)
assess only the existing positive-side atom B08.3.4. Its unchanged
weight is \(1/25\); the exact reviewed resulting score is

\[
\frac{1011}{25}+\frac1{25}=\frac{1012}{25}=40.48.
\]

The [scope audit](reviews/acceptance_scope_and_mass_domain_audit.md)
explains the domain distinction. The auxiliary upper endpoint is
not a critical mass. The original critical/residual witness must
still belong to \([-1/2592,1/2592]\) and satisfy the original
regularity and physical limiting quantifiers under B08.3.5. The
negative supplier, admissible tuning, interacting trajectory and
critical-source/locality identification remain open. No criterion,
weight, regulator or physical source prescription is changed.

The inherited highest-coefficient theorem receives no separate
award. This is the first complete explicit common-family upper
endpoint supplied for the existing previously uncredited atom.
Ledger application is kept in a separate scoring contribution,
as required by the current repository instructions.

## Three additional bounded results

These calculations concern the source-comparison route within the
original small mass cap. They earn no separate completion credit
and are not needed to replace any physical insertion in the
positive-endpoint theorem above.

| Calculation | Exact result | Scope |
| --- | --- | --- |
| [Complete source-plane transfer defect](endpoint/complete_source_plane_transfer_defect.md) | A one-history relative defect at most \(\varepsilon\) gives the sharp two-history bound \(\varepsilon(4+\varepsilon)\). | Arbitrary cutoff-dependent complex and nonfactorized source coefficients; both independent histories and every spinor output remain. |
| [Complete Wilson derivative forms](signed/complete_wilson_derivative_form.md) | Exact ordering of the two complete traced transport forms and both Haar generator identities. | Signed forms in the same kinetic-frame current column; no identification with a different physical composite. |
| [Gauge-dependent first-order forms](transport/complete_current_first_order_forms.md) | Coefficient-derivative costs are controlled in the closed first-order form domain using the actual complete-current logarithmic energy. | Gauge-dependent bounded multipliers and full outputs; the transported-curvature insertion is not substituted for that form. |

The [distinct review of those three results](reviews/independent_current_form_and_transfer_defect_review.md)
binds all nine original proof, checker and receipt files. Their
individual zero-credit statements concern those results alone.

## Verification and provenance

There are **eight primary exact check groups**: two in each of the
four programs. Repeated author and reviewer runs do not add groups.

| Program | Primary groups |
| --- | ---: |
| `mass/verify_explicit_positive_endpoint.py` | 2 |
| `endpoint/verify_complete_source_plane_transfer_defect.py` | 2 |
| `signed/verify_wilson_derivative_form.py` | 2 |
| `transport/verify_complete_current_first_order_forms.py` | 2 |

The mass checker retains the complete 192-dimensional rational-link
fixture, all 96 four-leaf clovers, every color and spinor output,
and the antiperiodic seam. It also verifies the full Clifford/source
norm identities, the exact coefficient budget, adverse-sign
polynomial controls, and the first-cutoff prime powers. These are
finite checks of the analytic proof, not a finite replacement for
the physical lattice family.

The [input provenance](input_provenance.json) binds fourteen original
Git blobs, including the unchanged input assessment and the pinned
external source-plane frequency theorem at
`375d6163f41b28920b69e719b300b5aaa38eb3a5`.
The [packet manifest](verification_manifest.json) binds the complete
output inventory and workflow. The gate is read-only:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/verify_packet.py --external-input-root ../pr207-inputs --assessment-input-root ../assessment-input
```

Hosted execution also requires and reports the exact three Git
checkouts. The workflow pins Python 3.12, SymPy 1.14.0 and both
action commits. Source-byte and accounting checks are distinct
from the separately attributed analytic acceptance.

## Attribution and research decisions

- `/root`: gauge-dependent form proof and checker; explicit integer
  endpoint proof and common manifest; packet integration.
- `/root/endpoint_structure`: source-plane transfer-defect theorem
  and checker; independent endpoint constant audit and mass checker.
- `/root/signed_estimate`: Wilson derivative-form theorem and checker;
  distinct implementation review of the endpoint and packet gate.
- `/root/acceptance_new`: distinct mathematical and criterion reviews,
  independent replays and exact acceptance arithmetic.

The initial effort sought a current-relative bound for the actual
transported-curvature insertion. That identification remains open.
A proposed heavy-mass coefficient derivation was stopped when the
review located the stronger inherited calibration; no duplicate
`heavy/` or `static/` proof is claimed. The final new endpoint
construction explicitly uses that calibration, a bound for all
remaining coefficients, and the unchanged one-sided acceptance.
All reviews are internal AI reviews, not external human refereeing
or formal proof-kernel verification.
