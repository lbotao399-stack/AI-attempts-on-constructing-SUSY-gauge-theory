# The original signed Majorana law on a centered tree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d39e8e845dfb782c678f3b26582f2f0e3f32d97e) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d838e4813e76f32ff455534774f56e67df1997ac) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For the axial step of November §§7.1 and 11.1 the [ordered shifts](Shift.lean) and [Majorana operator](Majorana.lean) use the same color action at the seam, in the Wilson kernel and in the totalized polarity. [Word](Word.lean) and [Rows](Rows.lean) preserve the alternating left sign, the row factors and the empty Pfaffian under determinant-one orthogonal color conjugation. [Collar](Collar.lean) and [Density](Density.lean) prove invariance for the two-bump Haar collar on all six plaquette orientations. [Series](Series.lean) and [Borel](Borel.lean) prove measurability for the original matrix series and measurable source rows.

[Source](Source.lean) evaluates arbitrary rows at the restored configuration and rotates them by the common root gauge. [Numerator](Numerator.lean) proves equivalence of integrability and equality of integrals under the measurable product-Haar equivalence. The iterated integral in `by_tree` requires integrability. [Vacuum](Vacuum.lean) and [Invariant](Invariant.lean) eliminate the tree array for the vacuum and measurable covariant rows. [Actual](Actual.lean) retains the original vacuum denominator. Its nonvanishing is equivalent to nonvanishing on the slice.

This fixed-tree identity uses Mathlib's totalized series, integral and division. It does not establish sign convergence, integrability, positivity, nonvanishing, averaging over tree choices, or the invariance of tagged predictors and likelihoods. The [input merge](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d39e8e845dfb782c678f3b26582f2f0e3f32d97e) supplies the B7 proof dependencies. All 13 added dependency inputs match upstream `a337701a4a28fcd94b1e3af4f198f0be53aeda63`.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/WeightedTree
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,665 upstream and 16 local modules use 108 library imports. Replay counted 14,040 constants, 6,430 named roots including 60 local, and 50 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `ac5587d144256e0583f6a06d3d58ee718f9a6f1958343639bded9f384083e01f`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
