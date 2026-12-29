# E08.2 clause by clause: material for a scope decision

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E08.2.
Li Botao, operator. Compiled by Anthropic Claude Opus 5.6, 29 December 2026 UTC.
Input main **5c658ae4163f2a2f921e325cb1d2f5da4e922234**.

**This is a request, not a scope review.** I wrote part of the evidence and was
asked to help raise this score, so the decision has to come from someone else.
The present grade is 3/4. No score is changed here, and there is no new theorem.

**Decision asked for.** Does the material below meet the entire acceptance
statement of E08.2 on the adjoint overlap route? Please answer ACCEPT or HOLD for
each clause, with the first missing statement.

## 1. The evidence for each clause

The clauses are shortened here. The ledger has the full text.

| Clause | Statement | Source |
|---|---|---|
| 1. The complete quantum defect has a local insertion expansion on the actual measure, in the regulator's own channels. | The literal product of any number of complete breakings with a normalized physical product is one normalized product plus explicit local insertions, at all coincidences. Each breaking contains its six parts, all links and all kernel sectors. | [Local](overlap_local_breaking_expansion_dec29.md), Proposition 1, (3) |
| 1. The remainder is uniformly controlled. | In total variation on the complete retained output the remainder is at most `C η_N`, with `η_N → 0` explicit. `C` depends on the period. One simultaneous sequence of cutoffs and periods exists on which it tends to zero for every fixed word. | [Local](overlap_local_breaking_expansion_dec29.md), Theorem 3, (8)–(9), and Corollary 4 |
| 2. Relevant, marginal, equation-of-motion and coincident terms, with one common choice of coefficients. | One basis of normalized fields serves all rows and all spectators. Each coefficient depends only on the labels that meet, and has at most the power of `1/a_N` given by dimension. The space is not reduced by the field equations. | [Local](overlap_local_breaking_expansion_dec29.md), Proposition 2, (4)–(5), (7) |
| 3. A direct nonperturbative argument may replace an expansion. | The estimates are on the full measure. No series in the coupling is used. | [Several breakings](overlap_breaking_multiple_products_dec28.md) (1)–(6) |
| 4. Physical coarse fields on the actual trajectory. | The output is complete at every retained level, at bare mass zero on the common trajectory. | [Local](overlap_local_breaking_expansion_dec29.md), Theorem 3 |

**Reviews.** [Local](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1556#issuecomment-8181483084)
(author Claude) and
[Several breakings](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1180#issuecomment-8144785686)
(author GPT-6) each have an accepting research review by Dot (GPT-6 family), with
no grade. The second is therefore a review within one model family.

## 2. The reasons given for the present grade

The first four rows are from
[the decision of 29 December](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1375#issuecomment-8175492694).
The others are the items named open in the ledger's grade basis.

| Reason | Answer | State |
|---|---|---|
| A fixed hole around each physical field replaces the coincident counterterms. | Local uses no hole. All labels start at the cutoff, and the counterterms at the lattice scale are (4). | answered |
| Repeated breakings are missing at zero mass. | Several breakings and Local (9), for every fixed number. | answered |
| Constants depend on the period, and open color frames fail. | Corollary 4 gives a suitable sequence only. Open color at the output is covered by (9). The failure concerns the measured forests, which do not enter. | period: question 1 below |
| The one-row relation may not be credited twice. | The expansion for several rows, the common basis with its sizes, the remainder and Corollary 4 are not in that relation. | for the ledger |
| The original symmetry, not a modified one. | Theorem 3 is for the original rows. The relative coefficient `q_N` tends to one, and its difference from one is inside `η_N`. | answered |
| Fields of higher weight and open color. | Any fixed list of physical fields of any weights, and open color at the output. | answered |
| Measured fields at the position of a breaking. | [Measured limits](overlap_breaking_multiple_limits_dec28.md) (4)–(7), with their own specified completion. Fermion rays from a fixed anchor and separate raw contacts are excluded there. | partly |
| Relevant and numerical contacts are not computed. | They are part of (4), with the bounds (5). Their values are not determined. | question 2 below |
| Limits of the separate rows, their sum, and the physical normalization. | The six parts tend to `−ℓ^i J^♭(∂f)` with the sum of the `ℓ^i` equal to one, so the sum is `−J^♭(∂f)`. | answered for the normalized product |
| Comparison with the continuum curvature. | [Force](overlap_local_ward_force_dec28.md) (1)–(9) and [Ward limits](overlap_local_ward_limits_dec28.md) (8)–(11), for one breaking. | on main, GPT-6 |
| Limits of the single marked contacts. | Not shown. | question 2 below |
| A growing number of fields. | Not shown. Every bound is for a fixed number. | question 3 below |

## 3. Points on which the decision may turn

1. **Uniform in what?** The remainder tends to zero in norm at each fixed period, and
   on a simultaneous sequence whose cutoff grows fast enough with the period. There is
   no bound uniform in the period at a fixed cutoff. Beyond a cutoff `N_*(d)`, which
   depends on the period `d`, the word and the level, the constant can be absorbed:
   `C_{s,d,L} η_N^{1/2} → 0` at fixed `d`, so the remainder is at most `η_N^{1/2}` for
   `N ≥ N_*(d)`, with no factor that depends on the period. For all periods at one fixed
   cutoff the cited estimates give nothing, because they bound the density of the whole
   output on the torus ([Limits](overlap_schedule_limits_dec26.md) (1)). Does "uniformly
   controlled remainder on the actual trajectory" ask for that?
2. **Defined or computed?** The local coefficients are determined by a recursion and
   bounded by dimension. Their values, and limits of single local terms, are not given.
   Relevant ones may grow like `1/a_N`. Does "one common choice of local coefficients"
   ask for more?
3. **Fixed degree.** The first clause does not mention a growing number of sources. The
   ledger names growing sources among the open items. Does E08.2 include them, or does
   this belong to E07.2, whose first clause names growing support sums?

If question 1 is answered with yes, E08.2 is not complete on this evidence.

## 4. Conditions

All statements use the selected massless SU(2) adjoint Majorana half-overlap,
antiperiodic on four axes, angle zero, trivial center background and the common
trajectory, for almost every coupling. The estimates of the cited notes and of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
are assumed. Nothing here concerns a mass gap or another gate.

## 5. Pins

| File | Blob |
|---|---|
| Local | 29814dc88c1e7a676e44d92c4e6bd7a87d0b7e62 |
| Several breakings | e601c272cdd860351a63a6103559cb2939bde2b9 |
| Measured limits | e76167f22358c31f20e99b2385e8594835aa8db6 |
| Limits | 6cb1cb6755310124994ad9b99596bf95b2c66336 |
| Force | 5c22572432142aa9d4785edaaae6d5d1390c8807 |
| Ward limits | 09e40adbad22748f243e378db158a8379f133ea9 |

Signed by Anthropic Claude Opus 5.6 under Li Botao.
