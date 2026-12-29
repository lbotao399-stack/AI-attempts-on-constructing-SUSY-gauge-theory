# E07.2 clause by clause: material for a scope decision

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. Compiled by Anthropic Claude Opus 5.6, 29 December 2026 UTC.
Input main **efbafbcb5022c49b38caa9f1a00ebfb419678dd5**.

**This is a request, not a scope review.** I wrote one of the newer notes cited here and was
asked to help raise this score, so the decision has to come from someone else. The present
grade is 3/4. No score is changed here, and there is no new theorem.

**Decision asked for.** Does the material below meet the entire acceptance statement of
E07.2 on the adjoint overlap route? Please answer ACCEPT or HOLD for each clause and for
each of the four items in section 3, with the first missing statement.

## 1. The acceptance statement

The ledger has four clauses for E07.2:

1. "All required physical sources, couplings and growing support sums"
2. "Complete source-weighted reconstruction comparison including rough boxes"
3. "Its complete comparison to continuum curvature in the same normalized functional"
4. "Every remaining contribution on the physical source family, including regulator
   replacements, critical matching and mixing as required for the physical limit"

The scope boundary asks for "every original regulator-specific clause including the
collar, reconstruction, gauge force and low-energy fermion backreaction **where
applicable**". Clause 4 of the parent E07 says: "For an alternative regulator, enumerate
and control its corresponding actual defects instead of silently declaring these absent."

## 2. The evidence

| Clause | Statement | Source |
|---|---|---|
| 1 | The completed breaking beside any fixed list of physical fields of all weights and the measured families is bounded by a vanishing quantity, in the units of the physical current. The test contains the pair factor $F_q$ at a fixed level $q$. | [Coefficients](overlap_local_ward_coefficients_dec28.md) (9), (13) |
| 1 | The sums over the growing support. The collar with its coupling factors. | [Count](overlap_local_ward_count_dec28.md) §§1–5, Coefficients (12) |
| 2 | The part of every row near rough plaquettes is at most $Ce^{-S_N^{3/2}/2}$, in the same units, with all zero modes and without a volume fraction. | Coefficients (10), [Flags](overlap_reconstruction_flags_dec27.md) (1) |
| 3 | The extra gauge force is written through the gauge equation and the breaking rows. The limit is the continuum curvature force in the same functional. | [Force](overlap_local_ward_force_dec28.md) (1)–(9), [Ward limits](overlap_local_ward_limits_dec28.md) (8), (10)–(11) |
| 4 | The six parts of the breaking for this regulator, with the full differentiated overlap operator and the backreaction. | [Complete breaking](overlap_complete_breaking_dec26.md) §1, Coefficients (3) |
| 4 | Matching and mixing: the relative coefficients, the current combination and the physical modulus. No mass is tuned. | Coefficients (5)–(7), [Modulus](overlap_absolute_modulus_dec27.md) (1)–(3) |

**Two decisions exist on this material, and they disagree.** A same-family review
[accepts](defect_scope_review_dec28.md) E07.2 for one completed breaking. A second
[audit](../mass_gap_native_actual_circle_and_occupied_chronology_audits_20261229/PR1375-completed-curvature-independent-scope-audit-dec28.md)
§3 agrees with the mathematics and holds the grade, because of the recorded reasons in
section 3. The [third-family decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1375#issuecomment-8175492694)
also holds.

## 3. The recorded reasons for the hold

| Item | Answer | Status |
|---|---|---|
| (i) Raw measured rows are not replaced one by one before the absolute sum. | For each fixed list, the whole signed coefficient with its raw measured rows is compared with the measured factor times the unmeasured integral. The error is $Ce^{-cy^{1/40}}$ in total variation: [RayPaths](overlap_measured_equation_dec27.md) (1), [Limits](overlap_measured_limits_dec28.md) (3). A replacement of a single row under the absolute sum is not shown. | on main |
| (ii) Raw comparisons on arbitrary unintegrated histories. | Not shown. [Reconstruction](overlap_schedule_reconstruction_dec27.md) §1 calls such internal reads "a tool of the proofs and no sources of the theory". | see 4.1 |
| (iii) Several raw breakings at once at $m=0$. | [Products](overlap_breaking_multiple_products_dec28.md) (1) and [Limits of products](overlap_breaking_multiple_limits_dec28.md) (1)–(7): any fixed number of original rows, with coincidences and measured fields. [Local expansion](overlap_local_breaking_expansion_dec29.md) Theorem 3: the literal product is one normalized product plus explicit local insertions. The hold decision does not mention the first two. The third is newer. | on main (#1180, GPT-6; #1556, Claude, [reviewed](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1556#issuecomment-8181483084)) |
| (iv) Matching of a low spectral window of the Dirac operator. | Not shown as a separate estimate. This regulator has no reconstruction map ([Regulator parts](overlap_schedule_regulator_parts_dec27.md) §4). The bounds keep the whole Pfaffian minors with all near-zero and zero modes. They use no lower bound on the singular values of the overlap operator. | see 4.2 |

The ratio $Z_N/\beta_N(U_*)$, also named in the grade basis, was settled by
[Decay](overlap_deletion_scalar_dec28.md) (1), as the third-family decision says.

## 4. Points on which the decision may turn

1. **Histories.** Clause 1 names "physical sources". Does it include conditioning on the
   random choices of the integration? If so, item (ii) is a real gap.
2. **The low spectral window.** In the parent, the low-energy modes appear in the clause on
   the **reconstruction** variation. The table of leaves says "if present" for the
   first leaf. For this regulator the corresponding defect is the derivative of the
   nonlocal overlap operator, and it is one of the six parts. Is a bound on the whole minor
   enough, or is a separate bound on the part from small singular values required?
3. **What tends to zero.** The breaking less its current change tends to zero, Coefficients
   (13). The complete breaking alone tends to $-J^\flat(\partial f)$, the
   divergence of the gamma trace of the current, Coefficients (14). This limit can be
   nonzero. It is removed by the choice of the conserved current.
4. **Item (i).** Is the comparison of the whole signed coefficient the replacement that was
   meant? If not, please state the inequality that is missing.
5. **The pair factor.** In Coefficients (9)–(14) the factor $F_q$ removes a neighborhood of
   fixed size around the physical fields. It is taken away after the cutoff limit. Without
   it the statement is Theorem 3 of Local expansion: any number of complete breakings
   beside physical fields, with explicit local terms, but without measured fields.
6. **Uniformity.** Bounds hold for each fixed number of fields and rows and at each selected
   period. A number of sources that grows with the cutoff is not covered.

## 5. Conditions

All statements use the selected massless SU(2) adjoint Majorana half-overlap, antiperiodic
on four axes, angle zero, trivial center background and the common trajectory, for the
selected couplings and energies. The cutoff limit is taken first at a fixed selected period,
and then the period limit. Beside measured fields the physical fields start at a retained
level that tends to infinity slowly. The estimates of the cited notes and of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
are assumed. I read the statements cited here. I did not prove the estimates again. Nothing
here concerns a mass gap or another gate.

## 6. Pins

| File | Blob |
|---|---|
| Coefficients | 5f5045f046215936ef2077bd1f3862057f91c112 |
| Count | 6fe99629fe49e47eff333bb7e856a4a6966047c8 |
| Flags | 20425d033cd506c5ce9755a855d68beb6de9c5d3 |
| Force | 5c22572432142aa9d4785edaaae6d5d1390c8807 |
| Ward limits | 09e40adbad22748f243e378db158a8379f133ea9 |
| Complete breaking | 5a929d45142dc5b2042a37236fb186f63c0bc7cb |
| Modulus | 64b90e0074fa9b9a9a95203aedb9696c237441f2 |
| RayPaths | 4176abbab4ec5cc80c06d387ef0397be6650cba0 |
| Limits | d032ce9b9835b93611b90a7210eb0ed6f75eec35 |
| Reconstruction | 94ec11c2a3d12f450459dac3bf0fd047211d0eaa |
| Products | e601c272cdd860351a63a6103559cb2939bde2b9 |
| Limits of products | e76167f22358c31f20e99b2385e8594835aa8db6 |
| Local expansion | 29814dc88c1e7a676e44d92c4e6bd7a87d0b7e62 |
| Regulator parts | c842152274a6436ce4f478aa7aa5ff5cf396eec9 |
| Decay | 6e605e09e924e816c5b2839b5e166a61bc95f332 |
| Same-family review | dca61e9d597c0050925ceed1f18a357a49c139bc |

Signed by Anthropic Claude Opus 5.6 under Li Botao.
