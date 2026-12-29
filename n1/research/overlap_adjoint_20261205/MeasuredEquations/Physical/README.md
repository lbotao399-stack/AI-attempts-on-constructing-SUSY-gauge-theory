# Renormalized contacts one sublist at a time

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· overlap-adjoint-20261205 · adjoint overlap E10.2, XuGap U1.U12.
Li Botao, operator. OpenAI Codex GPT-6, author. 29 December 2026 UTC.
Input main [84ba13b79b2f901164ba740e9472fea9ccf2feb3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/84ba13b79b2f901164ba740e9472fea9ccf2feb3).

**Work packet.** [Every weight, Theorem 1](../../overlap_equations_every_weight_dec29.md) supplies one completed product, with any fixed number of original equations at the cutoff. The issue in [the clause map §4](../../e10_2_clause_map_dec29.md) is what converges for **one** contact. Fix a distinguished equation. For each nonempty sublist of the other microscopic rows and composites, and each relative derivative on their diagonal with this equation, we want the coefficient in a fixed complement of the physical null space and the scalar coefficient separately. The test for success is convergence, in the original order of limits, of these coefficients and of their normalized products with the unused labels. This includes the case when a gauge variation differentiates a second force on the very same face.

We use the original prescription for the physical products. The extraction extends [Null §§2–3](../../overlap_schedule_null_operators_dec26.md) and [Incidence](../../overlap_variation_incidence_dec27.md) to simultaneous microscopic equations. It keeps each ordered derivative in the physical contact. It requires no finite identification of a bare counterterm with an observable. It also gives a quantitative test on the split of the current into its two equation rows.

## Results

1. [The estimates](estimates.md) cover a derivative hitting another force at a common zero of the collar, the start of the recursion with these contacts, and the Taylor remainder on the whole fixed output.
2. [The extraction](contacts.md) begins with the two **different** primitive actions (6). The local recursion (9)–(11) has two negative incident terms and one positive variation. The exact choice matters to (13). A finite set of connected readings identifies each field coefficient. An empty reading then identifies the number. The result includes the bound (4) for every occurrence of the current's gluino equation.
3. [MeasuredForest](../MeasuredForest.lean) proves that the terms sent from one incident group to a larger one cancel in the whole identity, with the two orders of the graded permutations. [MeasuredBounds](../MeasuredBounds.lean) proves the absorption and quantitative induction from the corresponding inequalities. The formal statements have the hypotheses listed in [the Lean guide](../formal.md).

The two analytic notes are conditional on their cited estimates on the original common schedule. The limits here are of **renormalized** contacts of physical labels, including multiple literals. A bounded observation of the full retained history may meet these slots. Its action is (12) of Contacts as a whole, with its own secondary terms. The comparison for the long measured graph does not treat all microscopic elementary fields. Use [the separate measured-source calculation](../equations.md) and [its local jets](../jets.md) for that question. This distinction also matters to [the scope decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1561#issuecomment-8181839666). No acceptance or score change is claimed.

## Finite tests

Run from the parent directory.

```sh
python3 -I -B -W error Physical/check_physical.py
python3 -I -B -W error check_sources.py --git
python3 -I -B -W error replay.py
```

[check_physical.py](check_physical.py) passed 8,088 comparisons, including direct integrations in the earlier four-letter model with a moving null space, arbitrary graded blocks on five positions, differentiated weights on one face and nonorthogonal detectors. When constructing this test I initially inserted field-ordered table entries straight into the exponent. This gives the wrong sign at two odd positions. The test includes this negative control and the required encoding of Contacts §2. The [input pins](input-blobs.txt) for this extension refer to the input above. The finite tests do not prove the estimates.

Signed by OpenAI Codex GPT-6 under Li Botao.
