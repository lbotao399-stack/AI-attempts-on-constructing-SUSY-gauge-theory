# B08 five-part refinement: reviewed map 1.1.0

Human operator: Li Botao. Proposal and bounded evidence audit: ChatGPT, GPT-6 Astra Pro, `/root/b08_transport_closure`. Client date: 26 November 2026, America/Los_Angeles. Machine receipt date: 27 November 2026 UTC.

**Status: reviewed for publication.** The [distinct scientific scope review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b488e320a1a0b61d99ebbba9f1a5845a1796a245/n1/research/cliff40_20261126/15/b08_finite_response/signal/reviews/scoring_scope_review.md) and [independent implementation review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b488e320a1a0b61d99ebbba9f1a5845a1796a245/n1/research/cliff40_20261126/15/b08_finite_response/reviews/scoring_implementation_review.md) accept the corrected five-part conjunction, bounded Wilson B08.1 evidence and exact accounting. Both reviews exist at immutable commit `b488e320a1a0b61d99ebbba9f1a5845a1796a245`. This accepted-publication finalization adds their actual pins and updates publication labels; every scientific criterion, weight and completion status is unchanged.

## 1. Exact accounting and preserved assessment

The existing 75 milestone identifiers, all original acceptance statements and dependency links, and all 225 original route records are retained. The original B08 Wilson aggregate remains open. Its weight remains one point. Five nested complete-or-zero parts each carry one integer unit with divisor five.

```text
Original total: 100
Revised total: 100 - 1 + 5*(1/5) = 100
Atomic gates: 75 - 1 + 5 = 79
Original Wilson assessment: 40
Revised Wilson accounting baseline: 40 + 1/5 = 201/5 = 40.2
Revised native original assessment: 25
Revised native four-corner assessment: 26
New mathematical score increment claimed by this revision: 0
```

Category budgets stay 10, 10, 25, 20, 20, 15. Wilson category B changes from 8 to 41/5=8.2 in the new accounting; no other category receives a revision credit. The [frozen old assessment](history/map_1_0_0/assessment.json), complete old ledger and old renderer remain in history/map_1_0_0. The amended renderer reproduces all four original schema-1 products byte for byte.

This is an explicit accounting baseline change for already proved finite-regulator work. It is not a newly proved mathematical increment of 0.2, not completion of original B08, and not a conversion of the separate 37/100 operational coverage inventory. New research is assessed separately against unchanged criteria in the selected version.

## 2. Original acceptance retained verbatim

1. Specify a gauge-invariant renormalization condition defining the soft gluino mass and prove the required bare trajectory exists in the interacting theory.
2. Wilson: control additive tuning and show the critical hopping trajectory stays in a domain where the needed locality and physical-source estimates apply.
3. Native: prove that the exact axial source symmetry fixes the soft-mass coefficient of the full renormalized local output, including induced higher-fermion terms. Merely setting the bare scalar mass to zero or studying a free pole does not qualify.

Original dependencies: B01, C13, A09.

## 3. Part definitions and boundaries

| Part | Complete obligation | Weight | Wilson assessment | Native assessments |
|---|---|---:|---|---|
| B08.1 | Physical mass prescription and complete finite-regulator response | 1/5 | complete | partial / partial |
| B08.2 | Physical well-posedness and required Ward determinant conditioning | 1/5 | partial | partial / partial |
| B08.3 | Actual physical mass tuning at each required regulator | 1/5 | partial | open / open |
| B08.4 | Compatible interacting bare trajectory and additive tuning | 1/5 | open | open / open |
| B08.5 | Critical locality/source domain and physical soft-mass identification | 1/5 | partial | partial / partial |

Every incomplete part earns zero. The original parent contributes no additional weight.

### B08.1 — Physical mass prescription and complete finite-regulator response

1. Specify one gauge-invariant physical soft-mass prescription from the complete normalized source functional, including regulator, boundary conditions, fields, physical units, source contacts and the exact domain on which any quotient is defined.
2. Derive its exact finite-regulator source and bare-parameter response, retaining the complete density, every source degree, all coincident contacts and normalization derivatives. Exact blocking or reference changes retain all compensation and source terms; a coordinate chain rule is stated only on its own explicit differentiability domain.
3. State the intended zero-soft-mass scaling condition without inferring actual denominator conditioning, critical-mass existence, a common trajectory or renormalized-output matching from these identities.

Scope boundary: Exact finite-regulator definition and identities only. A displayed quotient is restricted to its nonzero-denominator domain; this part does not assert the required physical determinant domain exists. Those physical suppliers are assigned to parts 2-5.

Wilson application:

- Use the original PR75 full-clover condition at N>=6, 3 dividing N and t=N/3, with periodic links, spatially periodic/temporally antiperiodic adjoint Majorana fields and the original common normalization. Keep all six Ward amplitudes, the full cubic defect and the physical condition N times the lattice Ward mass tending to zero.
- Retain the entire underlying source functional. The exact beta and mass response includes the gauge-action mark, the full Majorana mass mark, the explicit beta derivative of the cubic defect, all density and contact derivatives, and both independent copies when products of integrated amplitudes are represented by coarse integrals. Original RC is retained; no replacement condition RC-prime is substituted.

Native application, assessed separately on each normalized measure:

- Specify the physical soft-mass prescription for this native normalized measure and derive its complete finite-regulator mass/coupling and source response, with the native heat factor, all source contacts and zero-mode saturation retained.
- The native axial source selection rule and a same-cutoff removal of a bare mass are supporting inputs; a declared physical mass condition with its complete response must still be supplied. No Wilson formula is transferred without a proved application to this native measure.
### B08.2 — Physical well-posedness and required Ward determinant conditioning

1. Prove actual physical normalization and the nondegeneracy needed to evaluate the declared mass prescription on the parameter domains used for tuning and the required trajectory, with cutoff dependence sufficient for those uses.
2. For the original Wilson Ward quotient, control its original normalized determinant at the original physical separation and scale. Any reference comparison must establish the actual complete physical coefficient comparison on the same domain.
3. A proved equivalent physical prescription may use its own necessary well-posedness statement; this part does not require a physical spectral gap, an arbitrarily larger parameter strip or a particular proof method.

Scope boundary: Well-posedness of the physical mass condition, not the sign of its numerator or existence of a zero. Required lower bounds may have explicit cutoff dependence; no unrelated physical gap is imposed.

Wilson application:

- Establish the original Ward determinant nondegeneracy with the conditioning needed on the actual interacting mass/coupling domains used for the original prescribed physical sequence. An ordered limit at one fixed period does not establish this coupled domain.
- Preserve the full original common normalization and full transported source coefficients after every required independent integral; positivity of a contact Gram matrix or an auxiliary normalized kernel does not supply the determinant bound.

Native application, assessed separately on each normalized measure:

- Establish the normalization and well-posedness required by this native physical mass prescription on the construction domains. The Wilson determinant formula is not imposed on the native regulator.
### B08.3 — Actual physical mass tuning at each required regulator

1. Prove actual physical mass tuning at every regulator required by the construction and its specified coupling data, either by exact critical roots or by quantitatively controlled residuals sufficient for the original physical zero-soft-mass limit. Fixed-period ordered weak-coupling roots alone are insufficient.
2. Supply the existence estimates used by the chosen construction on the actual physical law. Opposite endpoint signs and a controlled response are a sufficient method, not additional mandatory assumptions when another complete existence proof is supplied.
3. If an output coupling is prescribed, solve the mass condition at that same physical coupling rather than at a different held-fixed parameter. A zero of a named auxiliary scalar coordinate is insufficient without its exact physical relation.

Scope boundary: Actual per-regulator tuning with the required controlled physical residual, not uniform compatibility of the choices or the full critical source/locality domain. Exact roots and uniqueness are required only if the chosen argument uses them; the original physical zero-soft-mass limit is the target.

Wilson application:

- Construct actual Wilson bare masses on the prescribed interacting coupling data at every required cutoff, in a verified parameter interval, either with exact original Ward mass zero or with quantified residuals whose product with N tends to zero on the required sequence. Keep the original physical condition and every term needed by the tuning argument.
- If a fixed physical output coupling is part of the chosen construction, provide simultaneous coupling/mass solvability; a fixed-bare-coupling bracket or an unproved mixed-response hypothesis does not meet that requirement.

Native application, assessed separately on each normalized measure:

- Show actual tuning of the declared native physical soft-mass condition at every required regulator, with either exact zeros or quantitative residuals sufficient for this route's physical zero-soft-mass limit, using its full source functional and coupling data. A bare scalar mass value alone is not the acceptance statement.
### B08.4 — Compatible interacting bare trajectory and additive tuning

1. Select the mass and coupling choices, including any controlled tuning residuals from part 3, as one compatible interacting bare trajectory over the cutoffs and physical scales of the stated construction, with the quantitative additive tuning and uniformity needed by original B08.
2. Keep the selected parameters inside the admissible parameter domains used in the mass argument. Establish compatibility and the original physical soft-mass limit for this same family; unrelated solutions at separate regulators do not suffice.
3. A direct trajectory construction is allowed. This part does not add full C14/C15 ultraviolet closure, a mandatory renormalization-map implementation, an infinite-volume theorem or a mass-gap theorem.

Scope boundary: The interacting trajectory and its additive tuning at original B08 scope, not a separate proof of the complete ultraviolet construction or every other milestone.

Wilson application:

- Prove a single compatible Wilson bare trajectory with the required additive mass counterterm control and N times the original physical Ward mass tending to zero on the stated running-coupling/cutoff sequence. The controlled residual option in part 3 remains admissible; exact roots are a sufficient method.
- Any backward or joint blocking argument must retain its complete physical action and source dependence. A direct proof meeting the same trajectory statement is equally admissible.

Native application, assessed separately on each normalized measure:

- Establish a compatible native bare trajectory with the uniformity, controlled residuals if used, and physical mass scaling required by this route. A same-cutoff source comparison alone does not prove this common trajectory.
### B08.5 — Critical locality/source domain and physical soft-mass identification

1. Prove that the actual critical trajectory remains in the locality and complete physical-source domain needed by its interacting construction, with the normalization, contacts and uniformities used there.
2. Identify the declared physical zero-soft-mass condition with the soft-gluino-mass coefficient of the complete renormalized local output, including all induced higher-fermion terms and the original conversion to physical units.
3. Retain the route-specific native axial-symmetry clause and the Wilson additive-tuning/source-domain clause of original B08. Bare mass zero, a free pole or an unrelated conditional source norm does not close this part.

Scope boundary: The actual critical locality/source domain and physical identification, not a change of regulator or a requirement for additional spectrum, confinement or vacuum classification results.

Wilson application:

- Keep the actual tuned Wilson trajectory within the locality and full physical-source domain used by the construction, including negative bare masses when required.
- Prove the original physical Ward prescription identifies zero renormalized soft mass in the full local output with every induced higher-fermion term and the physical N normalization retained.

Native application, assessed separately on each normalized measure:

- Prove that the exact axial source symmetry fixes the soft-mass coefficient of the full renormalized native local output, including induced higher-fermion terms, and that the required locality and physical-source estimates hold on the same trajectory.
- Apply the result to this route's own normalized gauge action; the original and four-corner native measures require separate applications or a proved comparison.

## 4. Conjunction and absence of added physical prerequisites

The five complete parts together must meet every unchanged original B08 acceptance clause on the same regulator route. They separate the physical prescription and exact finite response; well-posedness; actual tuning or quantitatively sufficient physical residuals at each required regulator; one compatible interacting trajectory with additive tuning; and its required locality/full-source domain with physical soft-mass identification. Exact roots, endpoint brackets, a particular coupled blocking map and any specific comparison norm are proof methods, not new universal requirements. For the original Wilson RC, a quantitatively controlled residual with N times the original Ward mass tending to zero is allowed throughout parts 3-5. The original B01/C13/A09 dependency links are retained. No complete C14/C15 theorem, physical mass gap or extra continuum theorem is added. The whole original parent is complete only when every part and the original aggregate scope are complete. While the parent is incomplete, complete parts receive their declared whole weights under map 1.1 only; the parent is never counted again.

| Original B08 clause | Where the unchanged obligation is retained |
|---|---|
| Gauge-invariant physical soft-mass prescription | Part 1 states the complete prescription and response; part 2 supplies its actual well-posedness; part 5 supplies the renormalized physical identification. |
| Required interacting bare trajectory exists | Part 3 proves actual tuning or quantitatively sufficient residuals at required regulators; part 4 establishes one compatible interacting trajectory with the required uniformity and original physical mass limit. |
| Wilson additive tuning and locality/source domain | Additive tuning remains in parts 3-4; the actual critical locality and full-source domain remains in part 5. |
| Native exact axial symmetry fixes the full renormalized mass coefficient, including higher-fermion terms | Part 5 retains this clause explicitly, on each native normalized measure; parts 1-4 give the corresponding declared physical prescription and trajectory obligations. |

The determinant condition belongs to the selected original Ward quotient because that quotient divides by it. It is required only on the domains and with the strength actually needed by the mass construction. The refinement does not demand an unrelated larger strip or a cutoff-independent unscaled determinant floor. A proved equivalent gauge-invariant physical prescription can use its own necessary well-posedness theorem.

Exact roots, endpoint brackets, strictly positive slopes, a particular inverse-map or backward-iteration algorithm, and a named comparison norm are sufficient methods where used. They are not mandatory additional hypotheses of this partition. The prescribed physical condition may be met by another complete tuning proof. In original Wilson RC, it is enough to prove a quantitative residual whose product with N tends to zero on the required sequence; exact zero at each cutoff is not a universal requirement. No physical mass gap, exponential clustering, full C14/C15 closure, extra thermodynamic-limit theorem, or new source restriction is added.

The exact finite response in part 1 is already established for the selected compact regulator; it is not an assumption that the interacting trajectory exists. Neither it nor the part allocation substitutes a conditional theorem for an unpaid physical input. The full conjunction retains the original physical completion target.

## 5. Existing evidence for the only credited part

The original physical Ward prescription and its mass response are due to **Claude Code (Anthropic, claude-fable-5-2), under Li Botao**, in PR75. The complete two-parameter response is by ChatGPT GPT-6 Astra Pro, the physical_mass agent, with a separate same-model-family curvature-agent review. The refinement preserves those attributions.

- [n1/research/team_20261124/b08/README.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md), Sections 1-3, equations (1.1)-(3.3). Original physical Ward mass prescription and exact mass response. Author: Claude Code (Anthropic, claude-fable-5-2), under Li Botao. The physical N normalization is retained; no physical endpoint, slope or trajectory is imported.
- [n1/research/stage30_20261124/wilson/ward/current_and_ward.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/ward/current_and_ward.md), Sections 5-7, equations (15)-(22). Exact original full-source Ward identity, including every contact, thermal seam and the point-split cubic defect.
- [n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/69a7af9016b7a02a9df451631da2b36521117231/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md), Sections 1-3, equations (7)-(14). Positive original finite thermal normalization for m>-1 and complete finite source bounds; the explicit volume loss is retained.
- [n1/research/stage45_curved_20261124/mass/independent_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/69a7af9016b7a02a9df451631da2b36521117231/n1/research/stage45_curved_20261124/mass/independent_review.md), Wilson normalization; complete physical Ward residual. Distinct AI analytic review of the original normalization and complete mass response; no trajectory credit in its original map.
- [n1/research/cliff40_20261126/13/coupled_physical_response.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md), Sections 1-2 and 6; exact identities (10)-(16), (20)-(21). Full finite compact source/parameter identities, original-contraction reality, explicit beta derivative of the cubic defect and normalized chain rules. A supplied output coordinate is only a conditional identity interface, not an actual interacting map supplier.
- [n1/research/cliff40_20261126/13/independent_curvature_agent_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/independent_curvature_agent_review.md), Scope accepted; independent derivation checks; original-source reality; acceptance decision. Separate ChatGPT GPT-6 Astra Pro curvature-agent review, distinct from the physical-mass author, accepting precisely the finite identity scope and retaining every physical supplier as open.

The actual checked identities include the complete finite Ward variation with all contacts and the cubic defect; the original full-clover quotient on its nonzero-determinant domain; all source degrees in the mass and gauge marks; the explicit negative beta-squared inverse coefficient from differentiating the cubic defect; and the full derivatives of the physical normalization. Original RC, physical N scaling, all induced source terms and two independent coarse integrations in products of amplitudes remain.

The positive original normalization is Z_m >= (1+m)^(6V) Z_gauge > 0 for m>-1. This supplies finite-regulator normalization on the original mass cap, while its volume dependence remains explicit. The exact mixed derivative is a derivative of the complete compact/Berezin integral, not an assertion about a favorable physical response sign.

The condition and response do not establish determinant conditioning on the required coupled strip, actual mass tuning or the required controlled residuals on the prescribed sequence, compatible all-cutoff tuning or critical source/locality membership. Those are the four unpaid parts. A coordinate chain rule conditioned on a differentiable output coupling is not an actual interacting output-coordinate theorem.

The original PR158 verifier was replayed with --check against its frozen certificate. It passed 16 full Clifford products, 3 complete original source rows, 18,432 independent mass-mark checks, 55,296 mixed jet checks and 6,144 normalized mixed checks, with coefficient digest 16fde45d2aa23d3475deb1dd49ae00a089a19818d552a6948c1d9994e11388ff. These finite auxiliary/spin checks retain their finite scope; the analytic compact-functional proof supplies the actual-model identities.

## 6. Native routes were separately reassessed

The native source records establish exact axial selection, complete finite source transport and same-cutoff mass removal. The assessed records do not supply a named native gauge-invariant physical mass prescription with the complete mass/coupling/source response required by part 1. The full renormalized-output identification and common trajectory also remain open. Accordingly every native part is uncredited; totals remain 25 and 26. This is an evidence assessment, not a declaration that native prescriptions are impossible. Wilson evidence is not transferred between different normalized measures.

## 7. Exact implementation and review requirements

Schema 2 stores positive integer credit_units and credit_divisor. The five units sum to the unchanged parent weight multiplied by its divisor. Each complete part earns its entire exact rational weight; partial, open and blocked parts earn zero. The original parent is not included a second time. The validator rejects a parent marked complete while a part is incomplete, and rejects all parts complete without aggregate full closure.

All scoring arithmetic uses fractions.Fraction. A dedicated exact formatter emits finite JSON decimal tokens such as 40.2 without converting to binary floating point. The assessment also records the explicit rational 201/5. Divisors with nonterminating decimals are rejected by this implementation. Original schema-1 input remains supported and retains byte-identical output.

The seven accounting tests exercise all 32 Wilson part-completion subsets, no double count of the parent, zero credit for all incomplete statuses, original-criteria/route/evidence preservation, exact JSON serialization, native route separation, malformed part budgets, cyclic part dependencies and missing review evidence. Changed statuses inside those tests are explicit synthetic accounting fixtures, not scientific closure claims.

The ledger now carries `review_status=accepted` and the generated assessment is labeled reviewed. The [distinct scientific scope review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b488e320a1a0b61d99ebbba9f1a5845a1796a245/n1/research/cliff40_20261126/15/b08_finite_response/signal/reviews/scoring_scope_review.md) accepts the conjunction and gate-1 evidence application; the [independent implementation review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b488e320a1a0b61d99ebbba9f1a5845a1796a245/n1/research/cliff40_20261126/15/b08_finite_response/reviews/scoring_implementation_review.md) independently checks and replays the exact accounting. Both immutable review sources are recorded in the revision metadata and the Wilson B08.1 closure evidence. These are distinct internal AI reviews, not human refereeing or formal verification. A passing program does not certify mathematics.

The reviewed candidate ledger is identified by SHA-256 `036814ce6a37ba8bde4ca031f7cccca139560a7e3fca2e9352b82a4bc57252a7`. The publication receipt records the exact metadata-only finalization diff. Finalization changes only the actual review pins, administrative publication statements and regenerated products. It appends two review records while preserving all 653 candidate evidence records, including the 650 original records. Original B08 remains open for Wilson and partial for both native routes. The latest assessment update cites the actual review commit and the previous canonical assessment `b1ad828db63243a62941cc7416fe970710ffc654`. No new mathematical score increment is claimed.
