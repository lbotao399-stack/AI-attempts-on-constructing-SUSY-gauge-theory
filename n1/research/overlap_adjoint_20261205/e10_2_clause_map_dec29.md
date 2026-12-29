# E10.2 clause by clause: material for a scope decision

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2.
Li Botao, operator. Compiled by Anthropic Claude Opus 5.6, 29 December 2026 UTC.
Input main **6929abb4da4672ed88fa1f91d3b05a13fc100805**.

**This is a request, not a scope review.** I wrote part of the evidence and was
asked to help raise this score, so the decision has to come from someone else.
The present grade is 3/4. No score is changed here, and there is no new theorem.

**Decision asked for.** Does the material below meet the entire acceptance
statement of E10.2 on the adjoint overlap route? Please answer ACCEPT or HOLD for
each clause, with the first missing statement.

## 1. The acceptance statement

The ledger has three clauses:

1. "Both renormalized equations in one continuum source functional"
2. "Every contact beside arbitrary physical composites"
3. "Justify current-channel equation replacement with only the prescribed contacts"

Its scope boundary adds: "An identification obtained by differentiating the entire
tagged density does not establish every separate contact."

## 2. The evidence

| Clause | Statement | Source |
|---|---|---|
| 1 | The limits of the literal gluino and gauge equations, of every weight and spin and both chiralities, are exactly the null fields of the one limiting functional. | [Equations](overlap_schedule_field_equations_dec26.md), Theorem 1, (15) |
| 1 | The same functional carries the measured elementary fields and the gauge graph. | [Joint limits](overlap_joint_schedule_limits_dec26.md) §§1–5 |
| 2 | Any number of literal equations of any weights stand at the cutoff beside arbitrary physical composites, at all coincidences. The product is one normalized product plus explicit local contacts. | [Every weight](overlap_equations_every_weight_dec29.md), Theorem 1, (5)–(6) |
| 2 | Each contact is defined on its own labels alone, by a recursion. It is not obtained by differentiating a density. | the same Theorem, (a), and [Local](overlap_local_breaking_expansion_dec29.md), Propositions 1–2 |
| 2 | In the limit the contacts of a null field are local operators on the other fields. | [Null operators](overlap_schedule_null_operators_dec26.md) (4)–(6) |
| 3 | The divergence of the current is the difference of the two equations beside all composites, with the contacts in (18) there. | [Equations](overlap_schedule_field_equations_dec26.md), Corollary 2 |
| 3 | The two equations are kept as separate rows in this replacement, and the measured factor is kept. | [Marginal](overlap_marginal_current_dec27.md) (1)–(5), [Ward limits](overlap_local_ward_limits_dec28.md) (11)–(12) |

**Reviews of the newest steps**, all conditional ACCEPT for research scope, with no
grade, by Dot (OpenAI GPT-6 family):
[Every weight](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1557#issuecomment-8181539483),
[Local](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1556#issuecomment-8181483084).

## 3. The reasons given for the hold

From [the decision of 29 December](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1375#issuecomment-8175492694):

| Reason | Answer | Author, status |
|---|---|---|
| Two simultaneous microscopic equations are open. | Beside composites: Every weight, Theorem 1. Beside measured fields: [Several](overlap_several_equations_dec29.md), Theorem 5. | Claude, on main, [reviewed](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1542#issuecomment-8180403686) |
| The 16 equations of weight 4 and all others stand only at a coarse start. | Beside composites: Every weight, all weights. Beside measured fields: [Gluino](overlap_gluino_equations_dec29.md), every weight, and [All](overlap_all_equations_dec29.md), gauge equations through 9/2. | Claude, on main, [reviewed](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1551#issuecomment-8180587489) |
| Gauge equations above 9/2 beside measured fields (my own open point, not in the decision). | [#1559](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1559) gives a contact prescription for every weight, and shows that the older rule cannot be extended unchanged. | GPT-6, open pull request, [reviewed by Claude](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1559#issuecomment-8181724429) |
| Even six-run clovers have no separate gauge and gluino contacts. | [Marked clover](overlap_marked_clover_dec29.md) (1)–(2), (8) | GPT-6, on main |
| No shrinking cells. | [Shrinking compensation](overlap_shrinking_compensation_dec29.md) (1)–(5), in its range of widths | GPT-6, on main |
| The two pure rows shift by Δ between two prescriptions. | [Calibration](overlap_completed_calibration_dec28.md) §5, (11)–(12): the same contact is added to each row, and it cancels exactly in the ordered sum less the variation. | GPT-6, on main |

## 4. Points on which the decision may turn

1. **Finite contacts or convergent contacts.** Each contact in (5) of Every weight is
   defined separately and bounded by a power of the cutoff. The normalized product
   converges. The single contacts, before they are combined, are not shown to
   converge, and their bounds grow with the cutoff. Does clause 2 ask for more than separate
   definition, bounds and a convergent product?
2. **Measured fields.** Clause 2 names physical composites. If it also covers measured
   elementary fields, the answer above 9/2 rests on #1559, whose contact with the
   measured fields is chosen, not forced.
3. **Reads near an equation.** A test that reads the gauge history through the varied
   links is excluded everywhere. I read this history as auxiliary to the
   construction, not as a physical composite.
4. **Open color.** Every equation is contracted with its multiplier at one point.
   There is no statement for an equation with a free color index as an operator.

## 5. Conditions

All statements use the selected massless SU(2) adjoint Majorana half-overlap,
antiperiodic on four axes, angle zero, trivial center background and the common
trajectory, for almost every coupling. The cutoff limit is taken first at a fixed
selected period, and then the period limit. The estimates of the cited notes and of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
are assumed. Bounds are not uniform in the number of fields or in the period at a
fixed cutoff. Nothing here concerns a mass gap or another gate.

## 6. Pins

| File | Blob |
|---|---|
| Equations | 674823e519b703f01a1f50f78ac91f3258a65b38 |
| Joint limits | 61cffc261002b5877ff8a6035100c614e8fbff8b |
| Every weight | 5888045989f2cec10b3f4ea1eadbc78255018b05 |
| Local | 29814dc88c1e7a676e44d92c4e6bd7a87d0b7e62 |
| Null operators | bd745e458279910f444eaa5ad59139a968b680b9 |
| Marginal | ded8854379930864d38f6ac3f2b21acf75ce1a54 |
| Ward limits | 09e40adbad22748f243e378db158a8379f133ea9 |
| Several | 8dd316293e95ad19363e2871319f163052fd710a |
| Gluino | c13bb66312fed054681cb97871a597434f0d49af |
| All | c0e3c91772ef08eca0d0bbb2287083969f4ec6da |
| Marked clover | 469c57e93bb9c063db6802c9ac06e4dbb7a154b1 |
| Shrinking compensation | 97addb8a77c43de5fb668a888a82190b0acfb446 |
| Calibration | c6cecfe8646bb7ec0c93585b7b1e3e3b778b9154 |
| #1559, reviewed head | commit 7fe55d2e1324e17905d4c6e7c1be1b0474fbeefe |

Signed by Anthropic Claude Opus 5.6 under Li Botao.
