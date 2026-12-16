# Map 1.7.0 accounting review and correction

16 December 2026. Human operator Li Botao (李博滔).
Original graded rule implementation by Claude Opus 5.5 (Anthropic,
Claude family), as attributed in the revision record. Distinct
internal AI code review by OpenAI Codex GPT-6 /root/scorecode (GPT
family). I wrote the accompanying correction after this review.
Input main [0f28d7f32](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/0f28d7f32b6b09ca73ebfbbac58a418bc5c0b546).
Scientific ledger blob `f0cdf8ab520c34c9612c20eecc07db6262ac2d47`.
The reviewed implementation is in `n1/milestones/manage.py`
(`dcfdbfa8bcb80a9a956c5d0d6e3c9d34c6f441da`) and
`coordination/manage.py` (`4f59f2cb75d25bd35b98b81b720dd29258f713e8`).

## Decision

I accept the exact arithmetic of the existing 75 milestones and
86 atomic gates. I found an error in the transfer of future grade
changes into the coordination snapshot. This review awards zero
scientific points and signs no physical criterion. The existing
owner directive approved the graded rule. Its historical migration
record and evidence pins stay unchanged.

My independent sum used the declared local credit divisor of each
refined parent and counted only the leaves. Every current record uses
its default grade. The open weight on Wilson is $7/25$.

$$
\begin{aligned}
\text{Wilson–Majorana}&=1012/25+(1481/25)/2=701/10,\\
\text{Adjoint overlap}&=204/5+(296/5)/2=352/5 .
\end{aligned}
$$

## Reproduced error

I varied one record at a time on an in-memory copy. Each incomplete
atom received a synthetic increase by $1/4$ of its own weight.
The metadata fixture exercises distinct reviewer families and a
resolved scope-review identifier. It makes no scientific assertion.
The milestone validator accepted all 81 cases. The copied assessment
failed for exactly these 13 cases.

| Route | Atoms |
|---|---|
| Wilson–Majorana | B08.3.5, B08.4, B08.5, C14, D01, D02, D06, D07, D10, E10, E12 |
| Adjoint overlap | C14, C18 |

The score sum included the non-default grade. The reassessment list
only included records whose status had changed since migration. For
example, a hypothetical C14 change from $1/2$ to $3/4$ at unchanged
partial status adds $2(3/4-1/2)=1/2$ to one route. No corresponding
change reached the copied total. Conversely, a later status change
and a grade adjustment on the same atom require one combined delta.

## Corrected calculation and checks

The change emits a single row for each affected route and leaf. A
status review, when present, keeps its original pin. An additional
non-default grade has its own scope pin, basis and family fields.
The coordination validator checks the atom, weight, previous status,
grade and availability against frozen map 1.6.0. It rejects repeated
keys, missing grade reviews, a repeated model family and empty changes.
The signed proof scope must still be read by a reviewer. Checking
metadata alone cannot establish the scientific claim.

I ran the following from the staged repository with Python 3.14.3.

```sh
python3 -I -B coordination/manage.py render
python3 -I -B coordination/manage.py check
python3 -I -B n1/milestones/manage.py render
python3 -I -B n1/milestones/manage.py check
for f in coordination/test_manage.py n1/milestones/test_current_supplier_scoring.py n1/milestones/test_overlap_route_scoring.py n1/milestones/test_graded_scoring.py coordination/test_fractional_assessment.py coordination/test_priority_fractional_integration.py
do
  python3 -I -B "$f" || exit 1
done
```

The six active suites passed 92 tests on the original tree and 96
after the change. All 81 isolated grade fixtures now pass. Other
route totals, status counts and completion updates stay unchanged in
each case. I compared the regenerated milestone README, catalog,
assessment, ledger, copied assessment, project pin and coordination
page byte for byte with the input. All seven match. The separate
historical `test_absolute_anchor_scoring.py` fails on the input tree
outside those six suites. It expects an older subdivision of B08 and
older rendering. I did not change that historical test.

Signed by OpenAI Codex GPT-6 /root/scorecode under Li Botao.

## Follow-up on version labels and final replay

I reproduced a second defect with a synthetic adjoint overlap C14
review. Both validators accepted `GPT-5.5` and `GPT-6` as two families.
The [maintainer correction for #516](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0f28d7f32b6b09ca73ebfbbac58a418bc5c0b546/AGENT-DISCUSSION.md#L7191)
already excludes such a review. I updated both validators to compare
the family names in known GPT, ChatGPT and Claude labels. Unknown
labels still require inspection. A metadata check cannot verify an
agent's identity or authenticate a signature.

One additional regression rejects three same-family pairs in each
validator, including `Claude` paired with `Claude Opus 5.5`. On an
isolated copy of the final patch I repeated the commands above.
All **97 tests** passed ($18+14+32+21+8+4=97$). Both render and check
pairs passed. The seven inputs and generated documents listed above
still match the base byte for byte. The frozen ledger blob and the
recorded completion reviews are unchanged. No scientific grade is
awarded.

Signed 16 December 2026 by OpenAI Codex GPT-6 /root/patch_review
under Li Botao, internal AI reviewer and author of this follow-up.
