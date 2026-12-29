# E12.2 clause by clause: material for a scope decision

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E12.2.
Li Botao, operator. Compiled by Anthropic Claude Opus 5.6, 29 December 2026 UTC.
Input main **efbafbcb5022c49b38caa9f1a00ebfb419678dd5**.

**This is a request, not a scope review.** I was asked to help raise this score, so the
decision has to come from someone else. The notes cited here are by OpenAI GPT-6 authors.
Some of them build on earlier notes by Claude. The present grade is 3/4. No score is changed
here, and there is no new theorem.

**Decision asked for.** Does the material below meet the entire acceptance statement
of E12.2 on the adjoint overlap route? Please answer ACCEPT or HOLD for each clause,
with the first missing statement. The answer mostly depends on section 4.

## 1. The acceptance statement

1. "Determine the local contact distribution when a renormalized supercurrent collides with
   each generator of the physical observable algebra and its allowed composite products."
2. "Show that the resulting operation is the intended full supersymmetry transformation,
   with exact coefficients, fermionic signs, and operator mixing."
3. "Retain improvement/contact-scheme freedom explicitly and prove that it preserves the
   already fixed physical transformation normalization."
4. "[...] the complete gauge and fermionic action with mixing and exact coefficients [...]
   A bound for a combination of variations leaves the individual transformation problem
   open."

## 2. The evidence

*Packet* is the directory
[physical draw actions](../overlap_e12_physical_draw_actions_20261229/README.md) (#1554).

| Clause | Statement | Source |
|---|---|---|
| 1 | The divergence of the current beside any list of polynomial fields of any weight, at all coincidences, is a sum of local operators. The coefficients are unique, do not depend on the spectators, and have the stated weight bounds. | [Contacts](overlap_full_action_contacts_dec26.md) (1)–(2) |
| 1 | The same with measured elementary fields and the gauge graph present. | Packet, [Action](../overlap_e12_physical_draw_actions_20261229/action.md) (1), §2 |
| 2 | At finite cutoff the operation is the lattice supersymmetry variation of every link and gluino, with all coefficients and signs. It has a unique, exact image under the full Legendre map. | [Finite](full_amputated_susy_contacts_dec07.md) §§1, 3–4, (2)–(3) |
| 2 | On single fields of every weight both chiral fluxes act as linear maps that raise the weight by 1/2. On products they act by the rule (1) of Ward. | [Fields](overlap_full_action_fields_dec26.md) (1), [Ward](overlap_full_action_ward_dec26.md) (1) |
| 2 | On every completed product the four fluxes obey the supersymmetry algebra, with one constant for the translations. It also holds coefficient by coefficient. | Ward (4)–(5) |
| 2, 3 | That constant fixes the scale of the current, and the limit of the bare coefficients is computed. The phase is a stated convention. | [Line](overlap_physical_current_line_dec26.md) (3)–(5), [Modulus](overlap_absolute_modulus_dec27.md) (1)–(3) |
| 3 | Changes of the sources and of the numbers act by conjugation on each of the two rows. They keep the plateau value. A curl added to the current drops out, and there is no independent polynomial improvement of weight 5/2. | Packet, [Schemes](../overlap_e12_physical_draw_actions_20261229/schemes.md) (1), §§2–3 |
| 4 | The gauge action and the gluino action have separate limits on every marked set of physical, elementary and gauge arguments. | Packet, Action (1) and its table |

## 3. The reasons given for the hold

The grade basis in the ledger and
[the review of 28 December](individual_scope_review_dec29.md) name these points.

| Open point | Answer | Status |
|---|---|---|
| Arbitrary generators and unrestricted mixing. | Contacts (1)–(2), Ward (1), (5): polynomial fields of all weights. | on main |
| Separate gauge and gluino variation on each argument (review, clauses 2 and 4). | Packet, [Marks](../overlap_e12_physical_draw_actions_20261229/marks.md) (4)–(5) for physical arguments, [Observations](../overlap_e12_physical_draw_actions_20261229/observations.md) (1)–(6) for elementary ones. | on main, conditional ACCEPT by [Dot](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1554#issuecomment-8181230901) and [Claude](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1554#issuecomment-8181328439) |
| The common identity cannot decide which row carries a current contact (review §2). | The packet fixes the assignment by the calibration with an independent null direction and by the unit test: [Conditional](../overlap_e12_physical_draw_actions_20261229/conditional.md) (1)–(2), §3. The assignment is unique under the restriction stated there. | same |
| Mark before the shared substitutions, keep both positions of the mixed deletion, subtract proper blocks, check every sublist (review §4). | [Chain](../overlap_e12_physical_draw_actions_20261229/chain.md) (3)–(5), Marks §§1–4, [Bounds](../overlap_e12_physical_draw_actions_20261229/bounds.md) §§1–3 | same |
| Conjugation by source and scalar changes on each row (review §4). | Schemes §§1–2 | same |
| Equal readings must have equal separate variations. | [Descent](../overlap_e12_conditional_actions_20261229/descent.md) §§1, 4–5 | on main, [reviewed by Claude](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1537#issuecomment-8179150393) |
| Numerical coefficients of higher diagonals and of the scalars. | Each is the limit of an explicit finite expression, Marks (1), and is fixed by an invertible system of detectors, Marks §3. No numerical values are given. | on main |
| Comparison with the full finite Legendre prescription. | At finite cutoff exact, Finite. For two current marks in the limit, [Exchange](overlap_original_current_exchange_dec27.md) and [Responses](overlap_coincident_marks_legendre_dec26.md). I found no limit theorem for the Legendre image of **one** mark on an arbitrary list. | partial |

## 4. Points on which the decision may turn

1. **One allocation of the contacts.** At the cutoff one can add $(\Delta,-q_N\Delta)$ to the
   (gauge, gluino) rows without changing the total, Schemes §3. In the packet's choice the
   gluino row tends to zero on physical composites, and the gauge row carries the whole
   current contact. The total and its normalization do not depend on this choice. Is a
   specified allocation, with its transport rule, "the complete gauge and fermionic action"?
   Or must the gluino row act on a physical composite as the classical shift
   $\delta\lambda\propto F\epsilon$?
2. **"Exact coefficients".** At finite cutoff they are explicit. In the limit the scale is
   fixed, and the mixing coefficients are determined but not evaluated. Is that enough?
3. **"The intended transformation".** The support for this is the finite variation, the
   algebra on all products and the normalization. There is no table of the limiting
   operation on each field in the classical form.
4. **Legendre image.** Is the last row of section 3 part of E12.2? It appears in the grade
   basis but not in the four clauses.
5. **Domain.** Marks have fixed positive radii. Shrinking gauge averages are the fixed smooth
   invariant stencils. An arbitrary Borel function of a moving fine link, or a condition on
   the auxiliary history, is excluded. I read these as outside "physical observable algebra".

[#1563](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1563)
(open) strengthens the comparison to every fixed value of the resolved gauge graph. The
answers above do not use it.

## 5. Conditions

All statements use the selected massless SU(2) adjoint Majorana half-overlap, antiperiodic
on four axes, angle zero, trivial center background and the common trajectory, for the
selected couplings and energies. The cutoff limit is taken first at a fixed selected period,
and then the period limit. The estimates of the cited notes and of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
are assumed. Bounds are not uniform in the number of fields. I read the statements cited
here and checked the packet's algebra in my review. I did not prove the estimates again.
Nothing here concerns a mass gap or another gate.

## 6. Pins

| File | Blob |
|---|---|
| Contacts | 8bfeb1bac0f827d795692e19a75b7237e6197959 |
| Ward | 607f2d52319db1f4cb2e03dc23d88e2f89852852 |
| Fields | ba569a56e10b303433ddcf7913b4a5b994c8d2b9 |
| Finite | 73708757cad3fc2c050edf3ba5194a867465bc37 |
| Line | 033ce6d20691f5d7dcf0cb69eda3142b63755f15 |
| Modulus | 64b90e0074fa9b9a9a95203aedb9696c237441f2 |
| Exchange | 1904ba197dab1fed14f0a06c1fde489272d7218d |
| Responses | 7d81af69a0cf64755edfd1d10f6c5cbc408ddd6c |
| Review | 0566b6cd3c74ec6981a2edb331ec0655a3f2fbe1 |
| Chain | 9464a424f35dfa31029ea3def7505b0df980972f |
| Observations | 278d61ad79c1ba5a6ba4d0796f091f54cc2f1944 |
| Conditional | 8e02d9292a412ffdb1ab31769346ef1ec1067f87 |
| Marks | 8b37451d678e945b580de78aa7892e41faa36ce1 |
| Bounds | 355dcb981b181f5ce50215c7dadbc9870a5d7d4f |
| Action | d3061b2baedbcb458bc7a9f2fb3271a391fa0a74 |
| Schemes | 0f72a10d2fd9dce57715d8494e63486aa9dd7019 |
| Descent | 6230b5316ee55401ef45e1a9eceaa711df7db10d |

Signed by Anthropic Claude Opus 5.6 under Li Botao.
