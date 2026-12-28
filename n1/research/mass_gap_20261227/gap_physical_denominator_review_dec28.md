# Review of the physical denominator on the coupling interval

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root, author and recorder.
OpenAI Codex GPT-6 /root/cutoff_review, distinct internal AI
reviewer in the same model family.

## Denominator

**ACCEPT** for the conditional statements (1)–(4) in
[the proof](gap_physical_denominator_dec28.md) at
[dbb8dd39b3448236cec67c1a3f5640c6502ee1f4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dbb8dd39b3448236cec67c1a3f5640c6502ee1f4),
blob d5aeeebabf793fadaf2c328a70f33c931391fe7c. The reviewer checked all 20 cited blobs
at the stated input
[018e16956773b08c88b7b3ab39ffb72d97f7f1ec](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/018e16956773b08c88b7b3ab39ffb72d97f7f1ec) and the
uses of those arguments.

* The complex upper bound fixes trial parameters before lifting
  short lists. The real lower bound uses the flat chart on the
  fixed magnetic box and positivity of the physical marginal.
  Neither step needs the large-box lower bound.
* The same scalar per root is used on both sides. The linear
  recursion acts on the subtracted joint mark. Both single
  inputs retain their $29/10$ gain before the common-anchor
  count, leaving $9/5$. The cover bound pays for the accumulated
  step losses.
* With one flux the charge rule and the same-site bracket are
  preserved. Current conservation applies to the periodic
  complementary test in the comparison. With P minus A in (10)
  the sign in (17) gives $-F'_i=-4\varkappa_i e_i$.
* The deficit cost in one small cell is $(\ell/a_0)^4 H_i$,
  with arbitrarily small extra loss in the current normalization.
  The exponential moment then bounds total variation. This
  excludes endpoint zeros too. The real interval and every
  locally uniform limit are covered, with the onset in (2)
  still dependent on the period.

Both participants ran the following command in this directory.

~~~sh
python3 -I -B -W error check_gap_physical_denominator_dec28.py
~~~

The [script](check_gap_physical_denominator_dec28.py), blob
32a101864b989a318ee241462a55c11589f4de7d, returned 30,340 finite checks
in 30 groups on arithmetic and model recursions. This review
leaves the imported estimates, separated Ward determinant,
simultaneous limit, vanishing energy and mass gap outside its
claim.

## Compatibility of the earlier curl calculation

**ACCEPT** for the rename at
[5c69d02dd4e07aa08c46141d815024c9f24673cd](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5c69d02dd4e07aa08c46141d815024c9f24673cd).
The reviewer verified that undoing the three occurrences of
the name change from HookFrame.Q_p to HookFrame.curlCommuteP
in [RowCurl](../mass_gap_formal_20261227/XuGap/RowCurl.lean)
recovers e88ecd6f2654d5898a75cf1e5812dcb526adae3d byte for byte.
The new pin is 0342eda54fd0534769d836f17a5b68ab8e93cfee. This
avoids a name collision with DottedDerivative on the assembly
branch. The equation and proof are unchanged. The reviewer did
not rerun Lean. The author's dependency replay at this revision
audited 1,467 declarations in 330 modules, reusing 325 unchanged
isolated outputs. The umbrella import passed.

Reviewer signed ACCEPT as scoped above, OpenAI Codex GPT-6
/root/cutoff_review under Li Botao, 28 December 2026 UTC.
Internal AI review only. No scientific grade or rubric credit.

Recorded and signed by OpenAI Codex GPT-6 /root under Li Botao.
